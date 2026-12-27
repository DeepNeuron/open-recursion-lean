"""Oriented closed triangulations and exact integer cut oracle. Python 3 + NumPy."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache
import json
from pathlib import Path
import numpy as np


def oriented(faces):
    """Propagate a consistent orientation from the first face."""
    todo = list(faces)
    out = [todo.pop(0)]
    while todo:
        arcs = {(i, j) for t in out for i, j in zip(t, t[1:]+t[:1])}
        for t in todo:
            pairs = list(zip(t, t[1:]+t[:1]))
            if any((i, j) in arcs or (j, i) in arcs for i, j in pairs):
                out.append(t[::-1] if any(e in arcs for e in pairs) else t)
                todo.remove(t)
                break
        else:
            raise ValueError("disconnected dual")
    return out


def audit(faces):
    n = 1+max(map(max, faces))
    arcs = [(i, j) for t in faces for i, j in zip(t, t[1:]+t[:1])]
    assert len(set(arcs)) == len(arcs) and all((j, i) in arcs for i, j in arcs)
    # A single link cycle at every vertex excludes pinched surfaces.
    for i in range(n):
        link = {}
        for t in faces:
            if i in t:
                j = t.index(i)
                link[t[(j+1)%3]] = t[(j+2)%3]
        start = next(iter(link))
        x = link.pop(start)
        while x != start:
            x = link.pop(x)
        assert not link
    return n, sorted(arcs), n-len(arcs)//2+len(faces)


def meshes():
    tet = list(combinations(range(4), 3))
    octa = list(product(range(2), range(2, 4), range(4, 6)))
    ico = []
    for i in range(5):
        j = (i+1) % 5
        ico.extend([(10,i,j),(i,j,i+5),(i+5,j,j+5),(11,i+5,j+5)])
    torus = []
    def id_at(x,y):
        return x%4 + 4*(y%3)
    for x,y in product(range(4),range(3)):
        a,b,c,d = [id_at(x+i,y+j) for i,j in [(0,0),(1,0),(1,1),(0,1)]]
        torus.extend([(a,b,c),(a,c,d)])
    # Exchange the diagonal 0--5 for 1--4 in a single quadrilateral.
    flip = [(0,1,4),(1,5,4)] + torus[2:]
    return {k:oriented(t) for k,t in zip(
        ["tetra","octa","icosa","torus","flipped"], [tet,octa,ico,torus,flip])}


@lru_cache(None)
def patterns(n, kmax):
    # Optimize signs on the smaller side, maximize independently on the other.
    # Fix the first sign to +1 by global reversal.
    z = []
    for k in range(1,kmax+1):
        sign = np.array([[1,*p] for p in product([-1,1],repeat=k-1)])
        for idx in combinations(range(n),k):
            t = np.zeros((len(sign),n),dtype=np.float64)
            t[:,idx] = sign
            z.append(t)
    x = np.vstack(z)
    return x, (x==0).astype(float)


def radius(w):
    # Integer sums exactly representable in binary64 in the recorded range.
    assert np.abs(w).max() <= 100000 and len(w) <= 12
    n = len(w)
    def scan(mat,k):
        x,y = patterns(n,k)
        return int((np.abs(x @ mat)*y).sum(1).max())
    return max(scan(w,n//2),scan(w.T,(n-1)//2))


def score(w, r=None):
    if r is None:
        r = radius(w)
    q = w*w
    S = int(q.sum())
    D = int((q.sum(0)+q.sum(1)).max())
    return Fraction(8*D*r*r,S*S)


def sign_scan(w, arcs):
    # Independent sign switches on rows and columns are cube symmetries.
    # Make each edge in a bipartite spanning forest positive.
    n = len(w)
    component = list(range(2*n))
    free = []
    for i,j in arcs:
        a,b = component[i],component[n+j]
        if a == b:
            free.append((i,j))
        else:
            component = [a if c == b else c for c in component]
    best = w.copy()
    counts = Counter()
    for s in product([1,-1],repeat=len(free)):
        for e,t in zip(free,s):
            w[e] = t
        r = radius(w)
        counts[r] += 1
        if r < radius(best):
            best = w.copy()
    print("  sign classes by radius", sorted(counts.items()))
    return best


def search(base, arcs, seed, steps):
    rng = np.random.default_rng(seed)
    best = base.copy()
    def quality(w):
        r = radius(w)
        return (score(w,r), r)
    key = quality(best)
    for _ in range(4):
        w = base.copy()
        if steps > 0:
            for e in arcs:
                w[e] = int(rng.choice([-1,1]))
        current = quality(w)
        for step in range(steps):
            e = arcs[rng.integers(len(arcs))]
            w[e] *= -1
            test = quality(w)
            if test <= current or rng.random() < .06*(1-step/steps):
                current = test
            else:
                w[e] *= -1
            if current < key:
                key,best = current,w.copy()
    # Keep every channel live. Optimize magnitudes independently on an
    # integer grid. A separate continuous experiment drops this constraint.
    w = 4*best
    for _ in range(3):
        for k in rng.permutation(len(arcs)):
            e = arcs[k]
            saved = w[e]
            for delta in (1,-1):
                w[e] = saved+delta
                if 1 <= abs(w[e]) <= 8 and score(w) < key[0]:
                    key = quality(w)
                    break
                w[e] = saved
    return best,w


def run():
    data = {}
    for name,faces in meshes().items():
        n,arcs,chi = audit(faces)
        assert chi == (0 if name in ("torus","flipped") else 2)
        print(name,n,len(arcs)//2,len(faces),chi,flush=True)
        base = np.zeros((n,n),dtype=np.int64)
        for e in arcs:
            base[e] = 1
        if n <= 6:
            signs = sign_scan(base.copy(),arcs)
            signs,weighted = search(signs,arcs,120,0)
        else:
            signs,weighted = search(base,arcs,345,80)
        cases = dict(uniform=base, signed=signs, weighted=weighted)
        if name == "torus":
            seam = base.copy()
            for i,j in arcs:
                if abs(i%4-j%4)==3:
                    seam[i,j] = -1
            assert all(seam[a,b]*seam[b,c]*seam[c,a]==1 for a,b,c in faces)
            assert seam[0,1]*seam[1,2]*seam[2,3]*seam[3,0]==-1
            cases["seam"] = seam
            defect = base.copy()
            defect[0,1] = defect[1,0] = -1
            cases["bond"] = defect
        data[name] = {}
        for label,w in cases.items():
            r = radius(w)
            print(" ",label,r,score(w,r),flush=True)
            data[name][label] = dict(radius=r, score=str(score(w,r)), weights=[int(w[e]) for e in arcs])
    Path("witnesses.json").write_text(json.dumps(data,indent=1)+"\n")


if __name__ == "__main__":
    run()
