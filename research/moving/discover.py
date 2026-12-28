"""Reproduce the tilted candidates via adjacency, adapted from recurrent-rings/six.py.
This is untrusted discovery code. Output is compared with the frozen rows.
"""
import numpy as np
from itertools import permutations
from math import lcm
from sympy import Matrix
from generate import G, X, E, SEEDS, primitive

SIG = np.c_[G[:,:16],np.tile(X[:,1],2),np.tile(X[:,2]*X[:,3],2),np.ones(len(G),dtype=np.int64)]
PERM = np.array([[E.index(tuple(sorted((p[i],p[j])))) for i,j in E]+[15,16,17,18]
    for a in [(0,1),(1,0)] for b in [(2,3),(3,2)] for c in [(4,5),(5,4)] for p in [a+b+c,b+a+c]])

PERM[1::2,16:18]=[17,16]

def orbit(w):
    return set(map(bytes,(w[PERM][:,None,:]*SIG).astype('<i4').reshape(-1,19)))

def directions(M,reverse):
    # The feasible directions solve M d >= 0, with M = -active rows.
    # Start from a simplicial cone and cut by the remaining inequalities.
    if reverse:
        M = M[::-1]
    basis = list(Matrix(M.T.tolist()).rref()[1])
    assert len(basis)==18 and len(M)<=48
    inv = Matrix(M[basis].tolist()).inv()
    inv *= lcm(*(int(t.q) for t in inv))
    assert all(x.is_Integer and abs(x)<2**22 for x in inv)
    V = primitive(np.array(inv.T.tolist(),dtype=np.int64))
    initial = V@M[basis].T
    assert np.all(np.diag(initial)>0) and np.count_nonzero(initial)==18
    used = set(basis)
    while len(used)<len(M):
        # Primitive directions are small. Check before each cross product.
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
            for j in pos[np.bitwise_count(active[pos]&active[i])>=16]:
                # Exactly two generators on the smallest common face.
                mask = int(active[i]&active[j])
                rays = -1
                while mask:
                    rays &= incidence[(mask & -mask).bit_length()-1]
                    mask &= mask-1
                if rays.bit_count()==2:
                    new.append(val[j]*V[i]-val[i]*V[j])
        V = np.vstack([V[val>=0],primitive(np.array(new,dtype=np.int64).reshape(-1,18))])
        used.add(cut)
    assert np.max(abs(V))<2**22 and np.all(V@M.T>=0)
    return V


def neighbors(w,reverse):
    assert max(abs(w))<2**20
    v,r = w[:18],int(w[18])
    slack = r-G@v
    assert r>0 and min(slack)==0
    V = directions(-G[slack==0],reverse)
    # Follow every ray to the first blocking inequality.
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
    assert np.max(abs(N))<2**20 and np.all(G@N[:,:18].T<=N[:,18])
    return N


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    start=np.zeros(19,dtype=np.int64); start[14]=start[-1]=1
    todo=[start]
    seen=orbit(start)
    for j,w in enumerate(todo):
        if j%50==0: print(j,len(todo),len(seen),flush=True)

        if not w[14]:continue
        for v in neighbors(w,False):
            if v.astype('<i4').tobytes() not in seen:
                todo.append(v)
                seen.update(orbit(v))
    assert np.array_equal(SEEDS,np.array(sorted(todo,key=lambda v:v[14]!=0)))
    print('Matched',len(todo),'representatives and',len(seen),'images.')
