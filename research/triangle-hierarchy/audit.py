"""Independent finite attack, Python 3.10+ and NumPy. All comparisons exact."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
import numpy as np


def signs(n):
    return 1 - 2*((np.arange(1 << n)[:, None] >> np.arange(n)) & 1)


def cycle(x, sites, reverse=(0, 0, 0), weights=(1, 1, 1)):
    a = x[:, 2*np.array(sites)]
    b = x[:, 2*np.array(sites)+1]*(1-2*np.array(reverse))
    p, m = (a+b)//2, (a-b)//2
    edges = p*np.roll(m, -1, axis=1)*weights
    assert np.all(np.count_nonzero(edges, axis=1) <= 1)
    return edges


def walsh(y):
    # Unnormalized transform, rows are functions.
    z = np.array(y, dtype=np.int64, copy=True)
    width = 1
    while width < z.shape[-1]:
        t = z.reshape(len(z), -1, 2*width)
        u, v = t[:, :, :width].copy(), t[:, :, width:].copy()
        t[:, :, :width], t[:, :, width:] = u+v, u-v
        width *= 2
    return z


def direct(y):
    N = len(y)
    n = N.bit_length()-1
    assert max(abs(y)) <= 1 and N == 1 << n
    V = Q(int(y@y), N)-Q(int(y.sum()), N)**2
    loads = []
    for i in range(n):
        diff = y-y[np.arange(N) ^ (1 << i)]
        loads.append(Q(int(diff@diff), 4*N))
    spec = walsh([y])[0]
    d = max(int(j).bit_count() for j in np.flatnonzero(spec))
    assert sum(int(t)**2 for t in spec[1:]) == V*N*N
    return d, V, max(loads), d*d*max(loads)/V**2


def shared_layers():
    for h in (1, 2, 3):
        x = signs(6*h)
        y = np.ones(len(x), dtype=np.int64)
        for j in range(h):
            y *= cycle(x, range(3*j, 3*j+3)).sum(axis=1)
        got = direct(y)
        v = Q(3, 4)**h
        assert got == (2*h, v, v/3, Q(4*h*h, 3)/v)
        print("shared", h, "degree, V, M, rho", got)


def reuse():
    # Root triangle on pairs 0,1,2. Every branch independently chooses
    # a child triangle on three of four sites. Ancestor reuse is intentional.
    x = signs(8)
    E = cycle(x, range(3))
    children = [cycle(x, s, r, w).sum(axis=1) for s in combinations(range(4),3)
                for r in product((0,1), repeat=3) for w in product((-1,1), repeat=3)]
    blocks = [np.unique(children*e, axis=0) for e in E.T]
    # Branch domains are disjoint, hence deduplication also holds for sums.
    N = len(x)
    masks = np.arange(N)
    bits = (masks[:, None] >> np.arange(8)) & 1
    degrees = bits.sum(axis=1)
    A,B,C = map(walsh, blocks)
    bc = (B[:,None,:]+C[None,:,:]).reshape(-1,N)
    best, histogram = {}, Counter()
    for i,a in enumerate(A):
        z = bc+a
        degree = ((z != 0)*degrees).max(axis=1)
        z[:,0] = 0
        w = z*z
        V = w.sum(axis=1)
        M = (w@bits).max(axis=1)
        # V and M both in units of 1/N². No float ranking or degree cap shortcut.
        assert np.all(V <= N*N)
        histogram.update(degree.tolist())
        for d in np.unique(degree):
            for j in np.flatnonzero((degree == d) & (V > 0)):
                num, den = int(d)**2*int(M[j])*N**2, int(V[j])**2
                if d not in best or num*best[d][1] < den*best[d][0]:
                    best[d] = num,den,i,j
    print("reuse",len(children)**3,"raw choices",list(map(len,blocks)),"branch sizes")
    print("distinct functions by degree",dict(sorted(histogram.items())))
    for d,(num,den,i,j) in sorted(best.items()):
        y = blocks[0][i]+blocks[1][j//len(C)]+blocks[2][j%len(C)]
        got = direct(y)
        assert got[-1] == Q(num,den) and got[0] == d
        print("reuse best", got)
    assert histogram == {2:20, 4:941172}
    assert {d: Q(a,b) for d,(a,b,_,_) in best.items()} == {2: Q(16,9), 4: Q(1024,121)}


if __name__ == "__main__":
    # Negative control. Asking for the same channel at a shared site lets
    # two terms fire together. A fixed assignment witnesses it.
    a,b,c,d,e,f = (1,1,1,1,1,-1)
    bad = (a+b)*(c+d)//4 + (c+d)*(e-f)//4 + (e+f)*(a-b)//4
    assert bad == 2
    shared_layers()
    reuse()
