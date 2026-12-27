"""Integer double description of the one-cell conditional maximum cone."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import isqrt, lcm
import numpy as np
from sympy import Matrix

EDGES = [(i,j) for i,j in combinations(range(6),2) if i//2 != j//2]
BASIS = [0,16,32,48,1,33,2,34,4,36,5,6,8,40,9,10]
ADJ_BASIS = [64,65,0,16,32,1,33,2,34,4,5,6,8,40,9,10]


def constraints(side):
    # Two terminals, four private signs. The first terminal
    # is fixed to +1 by simultaneous reversal of all six signs.
    assert side in (0,1,-1)
    rows = []
    for r,(parity,sense) in enumerate(product([1,-1],repeat=2)):
        for private in product([1,-1],repeat=4):
            x = (1,private[0],parity,*private[1:]) if side else (1,parity,*private)
            rows.append([-sense*x[i]*x[j] for i,j in EDGES] + [int(k==r) for k in range(4)])
    if side:
        # Choose the favorable parity separately for the two output signs.
        rows += [[0]*12+[1,0,-1,0],[0]*12+[0,side,0,-side]]
    return np.array(rows,dtype=np.int64)


def primitive(v):
    d = np.gcd.reduce(v,axis=1)
    assert np.all(d>0)
    return v//d[:,None]


def enumerate_rays(side=0,reverse=False):
    L = constraints(side)
    indices = ADJ_BASIS if side else BASIS
    basis = Matrix(L[indices].tolist())
    inverse = basis.inv()
    inverse *= lcm(*(int(t.q) for t in inverse))
    assert all(x.is_Integer and abs(x) < 2**20 for x in inverse)
    V = primitive(np.array(inverse.T.tolist(),dtype=np.int64))
    initial = V @ L[indices].T
    assert np.all(np.diag(initial)>0) and np.count_nonzero(initial)==16
    used = set(indices)
    largest = 16
    while len(used)<len(L):
        # For |V_ij| <= 2^20, evaluations fit in 2^24 and a new
        # unscaled entry in 2^45. No floating-point geometry is used.
        assert np.max(np.abs(V)) <= 2**20 and len(V)<2**25
        values = V @ L.T
        assert np.all(values[:,list(used)]>=0)
        left = sorted(set(range(len(L)))-used,reverse=reverse)
        def cost(j):
            return int(np.count_nonzero(values[:,j]<0))*int(np.count_nonzero(values[:,j]>0))
        cut = min(left,key=cost)
        a = values[:,cut]
        neg,pos = np.flatnonzero(a<0),np.flatnonzero(a>0)
        used.add(cut)
        if not len(neg):
            continue
        # tight[i] encodes the inequalities active at ray i. incidence[j]
        # is a Python integer with one bit per ray on hyperplane j.
        mask = sum(1 << j for j in used if j<64)
        tight = np.packbits(values[:,:64]==0,axis=1,bitorder="little").view("<u8").ravel() & np.uint64(mask)
        incidence = [int.from_bytes(np.packbits(values[:,j]==0,bitorder="little").tobytes(),
                                    "little") for j in range(len(L))]
        new = []
        for i in neg:
            # Adjacent rays span a two-face of a full 16-dimensional cone.
            # At least 14 common active constraints are necessary.
            for j in pos[np.bitwise_count(tight[pos]&tight[i])>=14-2*bool(side)]:
                common = int(tight[i]&tight[j])
                # The optional final two inequalities are outside the bit mask.
                rays = -1
                for k in range(64,len(L)):
                    if values[i,k]==values[j,k]==0:
                        rays &= incidence[k]
                while common:
                    rays &= incidence[(common & -common).bit_length()-1]
                    common &= common-1
                if rays.bit_count()==2:
                    new.append(V[i]*a[j]-V[j]*a[i])
        N = np.array(new,dtype=np.int64).reshape(-1,16)
        V = np.vstack((V[a>=0],primitive(N)))
        largest = max(largest,len(V))
    assert np.max(np.abs(V)) <= 2**20 and np.all(V @ L.T >= 0)
    rays = sorted(tuple(map(int,v)) for v in V)
    assert len(set(rays))==len(rays)
    print("peak rays",largest,"final",len(rays))
    return rays


def ceil_sqrt(n):
    r = isqrt(n)
    return r + int(r*r < n)


def charge(w):
    # Allocate twice each coefficient to its endpoints. For two edges
    # with a common endpoint, charge both entirely to that endpoint.
    support = [set(e) for e,c in zip(EDGES,w) if c]
    common = set.intersection(*support) if len(support)==2 else set()
    loads = [0]*6
    for (i,j),a in zip(EDGES,w):
        if common:
            loads[min(common)] += 4*a*a
        else:
            loads[i] += a*a
            loads[j] += a*a
    return sum(ceil_sqrt(1000000*t) for t in loads)


def certificate(ray,side=0):
    w = ray[:12]
    h = sum(ray[12:])
    bias = abs(ray[12]-ray[14])+abs(ray[13]-ray[15])
    assert h>=0
    q = charge(w)
    if not side:
        assert h>0 and 4*q <= 3000*h
        if 4*q == 3000*h:
            assert all(abs(c)==1 for c in w) and h==16 and bias==0
            return "flat"
        return "strict"

    # lambda = |test coefficient of the direct edge| / t.
    # For lambda <= 1/2, optionally split off the direct edge.
    low = min(q,abs(w[0])*1000+charge((0,)+w[1:]))
    assert 4*low <= 1000*(3*h+bias)
    if h==0:
        assert abs(w[0])==1 and not any(w[1:]) and bias==4
        return "direct"
    assert 16*q <= 1000*(12*h+5*bias)
    return "split" if 4*q > 1000*(3*h+bias) else "ordinary"


if __name__=="__main__":
    rays = enumerate_rays()
    # A different tie order for choosing the next halfspace.
    assert rays==enumerate_rays(reverse=True)
    print("charges",dict(sorted(Counter(map(certificate,rays)).items())))
    print("primitive ray sha256",sha256(repr(rays).encode()).hexdigest())

    for side in [1,-1]:
        print("adjacent",side)
        rays = enumerate_rays(side)
        assert rays==enumerate_rays(side,reverse=True)
        print("charges",dict(sorted(Counter(certificate(r,side) for r in rays).items())))
        print("primitive ray sha256",sha256(repr(rays).encode()).hexdigest())
