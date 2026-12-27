"""Sign-independent cut certificates, octahedron factorization and displacement control."""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from surfaces import meshes, audit


def certificates():
    # Each list selects the plus side of one fixed cut.
    sources = dict(tetra=[3],octa=[3,4,5],icosa=[0,3,6,10,11],
                   torus=[0,3,6,9],flipped=[0,1,7,10])
    print("surface | sink degrees | mean | radius floor | score floor")
    for name,faces in meshes().items():
        n,arcs,_ = audit(faces)
        X = sources[name]
        d = [sum(i in X and j == k for i,j in arcs) for k in range(n) if k not in X]
        mean = sum(Fraction(sum(abs(sum(s)) for s in product([-1,1],repeat=k)),2**k)
                   for k in d)
        r = min(h for h in range(sum(d)%2,sum(d)+1,2) if h >= mean)
        D = max(sum(i in e for e in arcs) for i in range(n))
        print(name, d, mean, r, Fraction(8*D*r*r,len(arcs)**2))


def split():
    data = json.loads(Path("witnesses.json").read_text())["octa"]["signed"]
    _,arcs,_ = audit(meshes()["octa"])
    w = dict(zip(arcs,data["weights"]))
    assert all(w[i,j] == w[j,i] for i,j in arcs)
    def tri(x):
        a,b,c,d,e,f = x
        return ((a+b)*(c+d)+(c-d)*(e-f)+(e+f)*(a-b))//4
    for x in product([-1,1],repeat=12):
        a,b = x[::2],x[1::2]
        p = [(u+v)//2 for u,v in zip(a,b)]
        m = [(u-v)//2 for u,v in zip(a,b)]
        raw = sum(w[i,j]*p[i]*m[j] for i,j in arcs)
        assert raw == 2*(tri(a)-tri(b))
    print("octahedron split verified on 4096 inputs")


def displaced(t):
    # Two single-sign octahedra share corner 0. Positive t moves each
    # center away from the shared vertex. Distances are in undistorted center-to-corner units.
    d = [(1+t)**2,(1-t)**2,1+t*t,1+t*t,1+t*t,1+t*t]
    def cell(x):
        a,b,c,e,g,h = [v/u for v,u in zip(x,d)]
        return (a+b)*(c-e)+(c+e)*(g-h)+(g+h)*(a-b)
    y = [cell(x[:6])+cell((x[0],)+x[6:]) for x in product([1,-1],repeat=11)]
    assert sum(y)==0
    r = max(map(abs,y))
    V = sum(v*v for v in y)/(len(y)*r*r)
    I = [sum((v-y[i^(1<<k)])**2 for i,v in enumerate(y))/(4*len(y)*r*r)
         for k in range(11)]
    return V, max(I), 4*max(I)/(V*V)


if __name__ == "__main__":
    certificates()
    split()
    print("displacement | variance | peak | score")
    for t in (Fraction(-2,25),Fraction(0),Fraction(2,25),Fraction(1,10)):
        print(t,*[round(float(q),8) for q in displaced(t)])
