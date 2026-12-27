"""Exhaust bond signs on fixed profiles or release all magnitudes in SLSQP."""
from itertools import combinations, product
from fractions import Fraction
import json
import sys


def profiles(n):
    # Window of the Fibonacci word. Aperiodic spacing with two bond scales.
    word = '0'
    while len(word) < n+2:
        word = ''.join('01' if c == '0' else '0' for c in word)
    x = [0]
    for c in word[3:n+2]:
        x.append(x[-1] + 1 + int(c))
    dist = [x[j]-x[i] for i, j in combinations(range(n), 2)]
    for shift in (0, 2, 5):
        yield [10000//(d+shift)**2 for d in dist]


def attack(n):
    import numpy as np
    from scipy.optimize import minimize
    i, j = np.triu_indices(n, 1)
    m = len(i)
    x = np.array([(1,*q) for q in product((1,-1), repeat=n-1)])
    A = x[:,i]*x[:,j]
    C = (A[1:] < 0).astype(float)
    B = np.array([(i==k)|(j==k) for k in range(n)],float)
    X = np.column_stack((A,np.ones(len(x)),np.zeros(len(x))))
    X = np.vstack((X,-X))
    rng = np.random.default_rng(901+n)
    saved = {}
    seeds = list(profiles(n))

    def goal(y):
        w, t = y[:m], y[-1]
        return -(w@w)/np.sqrt(t),np.r_[-2*w/np.sqrt(t),0,0.5*(w@w)/t**1.5]

    def record(w, trial, stage):
        if not np.isfinite(w).all() or max(abs(w)) < 1e-10:
            return
        v = np.rint(10000*w/max(abs(w))).astype(np.int64)
        sq = v*v
        S, D = int(sum(sq)),int(max(B@sq))
        cut = Fraction(n*int(min(C@sq)),S)
        if cut < 1:
            return
        rows = {tuple(sorted(abs(v[mask>0]))) for mask in B}
        if len(rows) != n:
            return
        K = Fraction(S*S,sum(int(a)**2 for a in sq))
        score = Fraction(D*int(np.ptp(A@v))**2,S*S)
        # Retain a separate winner outside the stronger two-step test.
        W = np.zeros((n,n),dtype=np.int64)
        W[i,j] = W[j,i] = v
        H = sum(int(a)**2 for a in (W@W)[i,j])
        group = 'concentrated' if K<=12 else (
            'two-step' if 12*sum(int(a)**2 for a in sq)+6*H>=S*S else 'outside')
        key = stage,group
        if key not in saved or score < saved[key][0]:
            saved[key] = score,dict(n=n,stage=stage,group=group,trial=trial,
                                    score=str(score),weights=v.tolist())

    # Quantized results are independently screened. Solvers can land on
    # nearly symmetric points, degenerate cuts or infeasible iterates.
    def escape(q):
        w = q[:m]
        W = np.zeros((n,n))
        W[i,j] = W[j,i] = w
        P = W@W
        d = P.diagonal()
        v = (w@w)**2-12.1*(sum(w**4)+0.5*sum(P[i,j]**2))
        grad = 4*(w@w)*w-12.1*(4*w**3+2*(P@W)[i,j]-(d[i]+d[j])*w)
        return v,np.r_[grad,0,0]

    for t in range({7:128,8:128,9:80,10:32}[n]):
        w = rng.choice([-1.,1.],m)
        if t%4<3:
            w *= np.array(seeds[t%4])*np.exp(rng.normal(0,0.25,m))
        else:
            w *= np.exp(rng.uniform(-2,2,m))
        record(w,t,'seed')
        f = A@w
        r = np.ptp(f)/2
        y = np.r_[w/r,-(min(f)+max(f))/(2*r),max(B@(w*w))/r**2]
        cut = C-1.005/n
        # Alternate the usual epigraph with slightly unequal site caps.
        # Only the unmodified score enters the final ranking.
        L = B if t//16%2 == 0 else B/np.linspace(0.962,1,n)[:,None]
        cons = [dict(type='ineq',fun=lambda q:1-X@q,jac=lambda q:-X),
                dict(type='ineq',fun=lambda q:q[-1]-L@(q[:m]**2),
                     jac=lambda q:np.column_stack((-2*L*q[:m],np.zeros(n),np.ones(n)))),
                dict(type='ineq',fun=lambda q:cut@(q[:m]**2),
                     jac=lambda q:np.column_stack((2*cut*q[:m],np.zeros((len(cut),2)))))]
        # Four schedules cycle independently of the starting geometry.
        mode = (t+t//4)%4
        if mode==3:
            cons.append(dict(type='ineq',fun=lambda q:escape(q)[0],
                             jac=lambda q:escape(q)[1]))
        elif mode:
            s, k = (1,11.9) if mode==1 else (-1,13)
            cons.append(dict(type='ineq',
                fun=lambda q:s*(k*sum(q[:m]**4)-sum(q[:m]**2)**2),
                jac=lambda q:np.r_[4*s*q[:m]*(k*q[:m]**2-sum(q[:m]**2)),0,0]))
        sol = minimize(goal,y,method='SLSQP',jac=True,constraints=cons,
                       bounds=[(None,None)]*(m+1)+[(1e-7,None)],
                       options=dict(maxiter=100,ftol=1e-10))
        record(sol.x[:m],t,'optimized')
        # Also test a declared perturbation of a possible symmetric limit.
        # The perturbation is scaled to at most 1% of the largest amplitude.
        v = sol.x[:m]
        record(v+max(abs(v))*0.01*w/max(abs(w)),t,'perturbed')
    for key in sorted(saved):
        print(json.dumps(saved[key][1],separators=(',',':')),flush=True)


if __name__ == '__main__':
    if len(sys.argv)==2 and sys.argv[1].isdigit():
        attack(int(sys.argv[1]))
    elif sys.argv[1:] == ['profiles']:
        for size in [7,8]:
            for index, weights in enumerate(profiles(size)):
                print(size,index,*weights)
    else:
        for size in [7,8,9,10]:
            attack(size)
