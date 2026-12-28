"""Exact box vertices in signed-transitive edge spaces."""
from collections import Counter
import json
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, lcm
from sympy import Matrix
from groups import actions, classes, lifts, closure


def primitive(v):
    d = gcd(*v)
    assert d
    return tuple(x//d for x in v)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


@lru_cache(None)
def vertices(features,reverse=False):
    # Cone of (edge-orbit amplitudes, constant, radius).
    rows = [tuple(s*u for u in row)+(s,1) for row in features for s in (1,-1)]
    if reverse:
        rows.reverse()
    dim = len(rows[0])
    basis = Matrix(rows).T.rref()[1]
    assert len(basis)==dim
    inv = Matrix([rows[i] for i in basis]).inv()
    inv *= lcm(*(int(v.q) for v in inv))
    rays = [primitive(tuple(map(int,col))) for col in inv.T.tolist()]
    assert all(dot(rows[j],r)>0 and sum(dot(rows[k],r)!=0 for k in basis)==1
               for j,r in zip(basis,rays))
    tight = [sum(1<<i for i in basis if i!=j) for j in basis]
    for j,row in enumerate(rows):
        if j in basis:
            continue
        val = [dot(row,r) for r in rays]
        pos = [i for i,a in enumerate(val) if a>0]
        neg = [i for i,a in enumerate(val) if a<0]
        keep = [i for i,a in enumerate(val) if a>=0]
        V = [rays[i] for i in keep]
        active = [tight[i] | ((1<<j) if not val[i] else 0) for i in keep]
        for p in pos:
            for q in neg:
                common = tight[p]&tight[q]
                if common.bit_count()<dim-2:
                    continue
                if any(i!=p and i!=q and t&common==common for i,t in enumerate(tight)):
                    continue
                V.append(primitive(tuple(val[p]*b-val[q]*a for a,b in zip(rays[p],rays[q]))))
                active.append(common|(1<<j))
        rays,tight = V,active
    assert all(v[-1]>0 and all(dot(row,v)>=0 for row in rows) for v in rays)
    assert len(set(rays))==len(rays)
    return tuple(sorted(rays))


def features(n,C):
    return tuple(sorted({tuple(sum(t*x[i]*x[j] for (i,j),t in col.items()) for col in C)
                         for x in product((-1,1),repeat=n) if x[0]==1}))


def classify(n):
    rows = []
    spectrum = set()
    for gens in actions(n):
        hist = Counter()
        total = 0
        for signs in lifts(n,gens):
            C = classes(n,gens,signs)
            f = features(n,C)
            V = vertices(f)
            assert V==vertices(f,True)
            sizes = [len(c) for c in C]
            vals = {Fraction(sum(m*a*a for m,a in zip(sizes,v)),v[-1]**2) for v in V}
            spectrum.update(vals)
            hist[str(max(vals))]+=1
            total += len(V)
        rows.append(dict(generators=gens,order=len(closure(n,gens)),
                         vertices=total,maximum_histogram=dict(sorted(hist.items()))))
    print(n,len(rows),sum(sum(row["maximum_histogram"].values()) for row in rows),
          sum(row["vertices"] for row in rows),len(spectrum),max(spectrum),flush=True)
    return dict(groups=rows,energy=[(t.numerator,t.denominator) for t in sorted(spectrum)])


if __name__=="__main__":
    report = {n:classify(n) for n in (7,8)}
    assert report[7]['energy'][-1]==(49,108)
    assert report[8]['energy'][-1]==(1,2)
    with open("transitive.json","w") as f:
        json.dump(report,f,indent=2)
        f.write("\n")
