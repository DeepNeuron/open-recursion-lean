"""Integer searches on sparse coupled rings. Scores are compared as fractions."""
from fractions import Fraction
from itertools import product
import json
from random import Random
import numpy as np


def seed(n,twist):
    P = np.zeros((n,n),dtype=np.int64)
    for i in range(n):
        P[i,(i+2)%n] = 1 if i<n-2 else twist[i%2]
    return P


def planted():
    P,W = (np.zeros((6,6),dtype=np.int64) for _ in range(2))
    for i in range(6):
        P[i,(i+2)%6] = (-1)**i
        for k in (0,1):
            W[i,(2*(i//2+1)+k)%6] = (-1)**k
    W = W+W.T
    A = (W-P)@P.T-P
    assert np.array_equal(P+(A+P)@P,W)
    return P,A


def scorer(n):
    # Evaluate half the cube using simultaneous reversal.
    u,v = np.triu_indices(n,1)
    x = np.array(list(product([-1,1],repeat=n-1)),dtype=np.int64)
    x = np.column_stack([np.ones(len(x),dtype=np.int64),x])
    masks = np.ascontiguousarray(x[:,u]*x[:,v])

    def score(P,A,g,t):
        # ||P||_inf=1, ||A||_inf<=10, |g|<=1. For t<=4 the
        # absolute row sums are at most 1,12,265,72876.
        assert 1<=t<=4 and abs(g)<=1
        # Dense programs stop at tick two, with much smaller output than
        # the worst-case fourth sparse tick.
        assert max(abs(A).sum(1)) <= (13000 if t==2 else 10)
        Q = P
        for _ in range(t-1):
            Q = P+(A+g*Q)@Q
        W = Q+Q.T
        np.fill_diagonal(W,0)
        S = int(W[u,v]@W[u,v])
        if not S:
            return None
        D = int((W*W).sum(1).max())
        f = masks@W[u,v]+np.trace(Q)
        lo,hi = int(f.min()),int(f.max())
        raw = Fraction(4*D*max(abs(lo),abs(hi))**2,S**2)
        centered = Fraction(D*(hi-lo)**2,S**2)
        return dict(n=n,t=t,g=g,P=P.tolist(),A=A.tolist(),S=S,D=D,lo=lo,hi=hi,
                    raw=str(raw),centered=str(centered))
    return score


def search(n,twist):
    # Allowed transport from self, forward, backward, rung and next rung.
    rng = Random(700*n+10*twist[0]+twist[1])
    P = seed(n,twist)
    score = scorer(n)
    edges = [(i,j) for i in range(n)
             for j in (i,(i+2)%n,(i-2)%n,i^1,((i+2)%n)^1)]
    best = None
    for trial in range(12):
        A = np.zeros_like(P)
        for e in edges:
            A[e] = rng.choice([-2,-1,0,1,2])
        t = 2+trial%3
        g = 1 if trial%2 else -1
        current = None
        for j in range(81):
            candidate = A.copy()
            if j:
                for _ in range(rng.choice([1,1,2,3])):
                    candidate[rng.choice(edges)] = rng.randint(-2,2)
            result = score(P,candidate,g,t)
            if result is None:
                continue
            val = Fraction(result['centered'])
            if current is None or val<=current:
                current,A = val,candidate
            if best is None or val<Fraction(best['centered']):
                best = result
    control = score(P,np.array(best['A']),0,best['t'])
    assert control is not None
    return best,control


def run():
    P,A = planted()
    for t,g in [(1,1),(2,1),(2,0),(3,1),(4,1)]:
        yield dict(case="planted",**scorer(6)(P,A,g,t))
    for n in (6,8,10,12):
        for twist in product([1,-1],repeat=2):
            best,control = search(n,twist)
            for case,row in [('search',best),('off',control)]:
                yield dict(case=case,twist=twist,**row)


if __name__=='__main__':
    with open('cases.jsonl','w') as f:
        for row in run():
            f.write(json.dumps(row,separators=(',',':'))+'\n')
            print(row['case'],row['n'],row.get('twist'),row['t'],row['g'],
                  float(Fraction(row['centered'])),flush=True)
