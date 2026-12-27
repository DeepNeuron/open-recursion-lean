"""Heuristic counterexample search. Recheck all selected integer weights independently."""
from fractions import Fraction
from itertools import combinations, product
import json
import numpy as np
from scipy.optimize import minimize,linprog


def setup(n):
    u,v = np.triu_indices(n,1)
    x = np.array([(1,*b) for b in product([1,-1],repeat=n-1)])
    M = x[:,u]*x[:,v]
    C = (M[1:]<0).astype(float)
    L = np.array([(u==i)|(v==i) for i in range(n)],float)
    return u,v,M,C,L


def candidate(w,M,C,L):
    if not np.isfinite(w).all() or abs(w).max()<1e-9:
        return None
    a = np.rint(w*10000/abs(w).max()).astype(np.int64)
    # S, D and every cut sum are exact integers well below 2^53.
    S = int(a@a)
    low = int(min(C@(a*a)))
    if low==0:
        return None
    D = int(max(L@(a*a)))
    f = M@a
    width = int(f.max()-f.min())
    return dict(weights=a.tolist(),score=str(Fraction(D*width**2,S**2)),
                cut=str(Fraction(len(L)*low,S)))


def solve(n):
    u,v,M,C,L = setup(n)
    m = len(u)
    X = np.column_stack([M,np.ones(len(M))])
    H = np.vstack([X,-X]).astype(float)
    G = np.column_stack([H,np.zeros(len(H))])
    rng = np.random.default_rng(802+n)
    winners = {}

    def consider(w,mode,trial):
        row = candidate(w,M,C,L)
        if not row:
            return
        for threshold in [0,0.25,1]:
            if Fraction(row['cut'])<threshold:
                continue
            key = mode,threshold
            if key not in winners or Fraction(row['score'])<Fraction(winners[key]['score']):
                winners[key] = dict(n=n,mode=mode,threshold=threshold,trial=trial,**row)

    def goal(z):
        w,d = z[:m],z[-1]
        return -(w@w)/np.sqrt(d),np.r_[-2*w/np.sqrt(d),0,0.5*(w@w)/d**1.5]

    # Attack one. Maximize the actual fractional objective, with three
    # different minimum cut constraints. Perturb an embedded triangle too.
    for j in range(96):
        w = rng.normal(size=m)
        if j%4==0:
            w *= 0.06
            for i,(a,b) in enumerate(zip(u,v)):
                if b<6 and a//2!=b//2:
                    w[i] += (-1)**(int(b) if b//2==a//2+1 else int(a))
        f = M@w
        r = (f.max()-f.min())/2
        z = np.r_[w/r,-(f.max()+f.min())/(2*r),max(L@(w*w))/r**2]
        beta = (0,0.251,1.001)[j%3]
        constraints = [dict(type='ineq',fun=lambda q:1-G@q,jac=lambda q:-G),
            dict(type='ineq',fun=lambda q:q[-1]-L@(q[:m]**2),
                 jac=lambda q:np.column_stack((-2*L*q[:m],np.zeros(n),np.ones(n))))]
        if beta:
            K = C-beta/n
            constraints.append(dict(type='ineq',fun=lambda q:K@(q[:m]**2),
                jac=lambda q:np.column_stack((2*K*q[:m],np.zeros((len(K),2))))))
        res = minimize(goal,z,jac=True,method='SLSQP',constraints=constraints,
                       bounds=[(-1,1)]*(m+1)+[(1e-6,1)],options={'ftol':1e-10,'maxiter':140})
        # Never rely on solver feasibility. Recompute from the rounded output.
        consider(res.x[:m],'direct',j)

    # Attack two. Look for a violation of the stronger row-norm inequality
    # by maximizing a supporting linear functional over the entire box.
    for j in range(160):
        w = rng.normal(size=m)
        for _ in range(6):
            row = np.sqrt(L@(w*w))
            grad = w*(L.T@(1/np.maximum(row,1e-10)))
            res = linprog(np.r_[-grad,0],A_ub=H,b_ub=np.ones(len(H)),bounds=(None,None))
            assert res.success
            new = res.x[:m]
            consider(new,'support',j)
            if np.max(abs(w-new))<1e-8:
                break
            w = new
    for item in winners.values():
        print(n,item['mode'],item['threshold'],float(Fraction(item['score'])),item['cut'],flush=True)
        yield item


if __name__=='__main__':
    with open('candidates.jsonl','w') as f:
        for n in (7,8):
            for r in solve(n):
                f.write(json.dumps(r)+'\n')
