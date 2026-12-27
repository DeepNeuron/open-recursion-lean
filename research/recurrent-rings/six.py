"""Exact vertex-orbit traversal of the box for six physical signs."""
from itertools import combinations, permutations, product
from math import isqrt, lcm
import json
import numpy as np
from sympy import Matrix

EDGES = list(combinations(range(6), 2))
X = list(product([1, -1], repeat=6))[:32]  # x0 = 1
A = np.array([[x[i]*x[j] for i,j in EDGES]+[1] for x in X], dtype=np.int64)
G = np.vstack([A,-A])
PERMS = np.array([[EDGES.index(tuple(sorted((p[i],p[j])))) for i,j in EDGES]+[15,16]
                  for p in permutations(range(6))])
SIGNS = np.column_stack([G,np.ones(64,dtype=np.int64)])


def primitive(rows):
    d = np.gcd.reduce(rows,axis=1)
    assert np.all(d>0)
    return rows//d[:,None]


def directions(M,reverse):
    # The feasible directions solve M d >= 0, with M = -active rows.
    # Start from a simplicial cone and cut by the remaining inequalities.
    if reverse:
        M = M[::-1]
    basis = list(Matrix(M.T.tolist()).rref()[1])
    assert len(basis)==16 and len(M)<=32
    inv = Matrix(M[basis].tolist()).inv()
    inv *= lcm(*(int(t.q) for t in inv))
    assert all(x.is_Integer and abs(x)<2**22 for x in inv)
    V = primitive(np.array(inv.T.tolist(),dtype=np.int64))
    initial = V@M[basis].T
    assert np.all(np.diag(initial)>0) and np.count_nonzero(initial)==16
    used = set(basis)
    while len(used)<len(M):
        # Dot products are below 2^26, new coordinates below 2^49.
        assert np.max(abs(V))<2**22
        a = V @ M.T
        assert np.all(a[:,list(used)]>=0)
        left = sorted(set(range(len(M)))-used,reverse=reverse)
        cut = min(left,key=lambda i:int((a[:,i]<0).sum())*int((a[:,i]>0).sum()))
        val = a[:,cut]
        pos,neg = np.flatnonzero(val>0),np.flatnonzero(val<0)
        active = (a==0).astype(np.int64) @ np.array([1<<j if j in used else 0
                                                    for j in range(len(M))],dtype=np.int64)
        incidence = [int.from_bytes(np.packbits(a[:,j]==0,bitorder="little").tobytes(),
                                    "little") for j in range(len(M))]
        new = []
        for i in neg:
            for j in pos[np.bitwise_count(active[pos]&active[i])>=14]:
                # Exactly two generators on the smallest common face.
                mask = int(active[i]&active[j])
                rays = -1
                while mask:
                    rays &= incidence[(mask & -mask).bit_length()-1]
                    mask &= mask-1
                if rays.bit_count()==2:
                    new.append(val[j]*V[i]-val[i]*V[j])
        V = np.vstack([V[val>=0],primitive(np.array(new,dtype=np.int64).reshape(-1,16))])
        used.add(cut)
    assert np.max(abs(V))<2**22 and np.all(V@M.T>=0)
    return V


def neighbors(w,reverse):
    assert max(abs(w))<2**20
    v,r = w[:16],int(w[16])
    slack = r-G@v
    assert r>0 and min(slack)==0
    V = directions(-G[slack==0],reverse)
    # Slack is below 2^25. Rates are below 2^26, products below 2^51.
    out = []
    for d in V:
        rates = G@d
        # First blocking facet. Compare fractions by cross multiplication.
        eligible = np.flatnonzero(rates>0)
        assert len(eligible)
        k = eligible[0]
        for j in eligible[1:]:
            if slack[j]*rates[k]<slack[k]*rates[j]:
                k = j
        assert slack[k]>0
        out.append(w*rates[k]+np.append(d,0)*slack[k])
    N = primitive(np.array(out))
    assert np.max(abs(N))<2**20 and np.all(G@N[:,:16].T<=N[:,16])
    return N


def orbit(w):
    assert max(abs(w))<2**15
    return {row.tobytes() for row in (w[PERMS][:,None,:]*SIGNS).astype('<i2').reshape(-1,17)}


def verify(w):
    t = list(map(int,w))
    loads = [sum(c*c for e,c in zip(EDGES,t) if i in e) for i in range(6)]
    q = [isqrt(a*10**6) for a in loads]
    q = [b+int(b*b<a*10**6) for b,a in zip(q,loads)]
    assert sum(q)<=3*t[-1]*10**3
    return sum(q)==3*t[-1]*10**3


def equality_orbit():
    v = []
    for i,j in EDGES:
        if i//2==j//2:
            v.append(0)
        elif j//2==i//2+1:
            v.append((-1)**j)
        else:
            v.append((-1)**i)
    return orbit(np.array(v+[0,4],dtype=np.int64))


def run(start,reverse):
    todo = [np.array(start,dtype=np.int64)]
    seen = orbit(todo[0])
    tight = set()
    report = []
    for w in todo:
        size = len(orbit(w))
        if verify(w):
            tight.update(orbit(w))
        N = neighbors(w,reverse)
        report.append(dict(point=list(map(int,w)),size=size,neighbors=len(N)))
        for v in N:
            assert max(abs(v))<2**15
            if v.astype('<i2').tobytes() not in seen:
                todo.append(v)
                seen.update(orbit(v))
    assert sum(row['size'] for row in report)==len(seen)
    assert tight==equality_orbit()
    print("orbits",len(todo),"vertices",len(seen),"tight",len(tight),flush=True)
    return seen,report


if __name__=="__main__":
    first,report = run([0]*15+[1,1],False)
    second,_ = run([1,0,1,1,1,-1,-1,1,0,1,1,-1,0,1,-1,0,4],True)
    assert first==second
    with open("vertices.jsonl","w") as f:
        for row in report:
            f.write(json.dumps(row)+"\n")
