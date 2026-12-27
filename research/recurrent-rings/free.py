"""Search directly in coefficient space, then realize the result at tick two."""
from fractions import Fraction
from itertools import product
import json
import numpy as np
from scipy.optimize import minimize
from search import scorer, seed, planted


def optimize(n):
    u,v = np.triu_indices(n,1)
    m = len(u)
    loads = np.array([(u==i)|(v==i) for i in range(n)],dtype=float)
    x = np.array([(1,*a) for a in product([1,-1],repeat=n-1)],dtype=float)
    M = np.column_stack((x[:,u]*x[:,v],np.ones(len(x)),np.zeros(len(x))))
    G = np.vstack([M,-M])
    # z holds unordered edge coefficients, offset and squared load cap.
    def objective(z):
        w,d = z[:m],z[-1]
        return -(w@w)/np.sqrt(d),np.r_[-2*w/np.sqrt(d),0,0.5*(w@w)/d**1.5]

    def jac(z):
        return np.column_stack((-2*loads*z[:m],np.zeros(n),np.ones(n)))

    def cap(z):
        return z[-1]-loads@(z[:m]**2)

    rng = np.random.default_rng(707+n)
    score = scorer(n)
    P = seed(n,(1,-1))
    B,A = planted()
    W = np.zeros_like(P)
    W[:6,:6] = B+(A+B)@B
    best = {}
    for j in range(18):
        label = ['random','near','balanced'][j%3]
        w = rng.normal(size=m)
        if label=='near':
            w = W[u,v]+0.07*w
        if label=='balanced':
            w = np.sign(w)
        f = M[:,:m]@w
        c = -(f.max()+f.min())/2
        radius = (f.max()-f.min())/2
        z = np.r_[w/radius,c/radius,max(loads@(w*w))/radius**2]
        constraints = [dict(type='ineq',fun=lambda q:1-G@q,jac=lambda q:-G),
                       dict(type='ineq',fun=cap,jac=jac)]
        if label=='balanced':
            # With rounding margin, demand at least half the average
            # bit influence at every site. Check again after quantization.
            L = loads-1.01/n
            constraints.append(dict(type='ineq',fun=lambda q:L@(q[:m]**2),
                jac=lambda q:np.column_stack((2*L*q[:m],np.zeros((n,2))))))
        res = minimize(objective,z,jac=True,method='SLSQP',constraints=constraints,
                       bounds=[(-1,1)]*(m+1)+[(1e-6,1)],options={'ftol':1e-9,'maxiter':100})
        z = res.x
        if abs(z[:m]).max()<1e-9:
            continue
        programmed = np.zeros_like(P)
        programmed[u,v] = np.rint(1000*z[:m]/abs(z[:m]).max()).astype(np.int64)
        if label=='balanced':
            squares = programmed[u,v]**2
            if n*min(loads@squares)<sum(squares):
                continue
        A = (programmed-P)@P.T-P
        row = score(P,A,1,2)
        if label not in best or Fraction(row['centered'])<Fraction(best[label]['centered']):
            best[label] = dict(case=label,trial=j,converged=bool(res.success),**row)
    assert set(best)=={'random','near','balanced'}
    return best.values()


if __name__=='__main__':
    with open('dense.jsonl','w') as f:
        for n in (6,8,10,12):
            for row in optimize(n):
                print(n,row['case'],float(Fraction(row['centered'])),flush=True)
                f.write(json.dumps(row,separators=(',',':'))+'\n')
