"""Independent coverage check. Input: 26 proposed representatives only.
Represent the tangent cone in contact slack coordinates, then enumerate the
positive circuits by imposing the kernel equations one at a time. Exact
Python integers and SymPy rationals. No import from the original traversal.
"""
from itertools import product,permutations,combinations
import math,json,sympy as sy
from pathlib import Path
from fractions import Fraction as Q
P=Path(__file__).resolve().parent
records=[json.loads(x) for x in (P.parent/'recurrent-rings'/'vertices.jsonl').read_text().splitlines()]
e=list(combinations(range(6),2))
A=[tuple(x[i]*x[j] for i,j in e)+(1,) for x in product([1,-1],repeat=6) if x[-1]==1]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def primitive(v):
    d=math.gcd(*v)
    return tuple(x//d for x in v)
def orbit(v):
    w=v[:15]; c,r=v[15:]
    perms={tuple(w[e.index(tuple(sorted((p[i],p[j]))))] for i,j in e) for p in permutations(range(6))}
    return {tuple(b*t*sign for b,t in zip(u+(c,),row))+(r,) for u in perms for row in A for sign in (-1,1)}
def positive_circuits(M):
    # slack s >= 0 can be realized iff s is orthogonal to ker M^T
    m=M.rows
    equations=[]
    for n in M.T.nullspace():
        d=math.lcm(*(int(z.q) for z in n))
        equations.append(tuple(int(a*d) for a in n))
    assert m-len(equations)==16
    rays={1<<i:tuple(int(i==j) for j in range(m)) for i in range(m)}
    for step,eq in enumerate(equations):
        pos=[];neg=[];out={}
        for b,x in rays.items():
            t=dot(x,eq)
            if t==0:out[b]=x
            elif t>0:pos.append((b,x,t))
            else:neg.append((b,x,t))
        # Any new minimal support is the union of a positive and a
        # negative ray, and uses at most rank + 1 slack coordinates.
        # Discard supersets in increasing cardinality, including duplicates.
        groups=[{} for i in range(step+3)]
        for b,x,t in pos:
            for c,y,u in neg:
                z=b|c; k=z.bit_count()
                if k<=step+2 and z not in out:groups[k].setdefault(z,(x,t,y,u))
        for group in groups:
            for z,(x,t,y,u) in group.items():
                # A support contains a smaller feasible support iff it
                # contains one of the already accepted minimal supports.
                if any((s&z)==s for s in out):continue
                out[z]=primitive([t*b-u*a for a,b in zip(x,y)])
        rays=out
    return rays.values()
def check(w):
    v=w[:16];r=w[-1]
    vals=[dot(row,v) for row in A]
    assert max(map(abs,vals))==r
    M=sy.Matrix([[-(y//r)*b for b in a] for a,y in zip(A,vals) if abs(y)==r])
    basis=M.T.rref()[1]; assert len(basis)==16
    H=M[list(basis),:].inv(); scale=math.lcm(*(int(n.q) for n in H))
    B=[[int(n*scale) for n in row] for row in H.tolist()]
    nbr=set()
    for s in positive_circuits(M):
        d=tuple(dot(b,[s[i] for i in basis]) for b in B)
        der=[dot(a,d) for a in A]
        t=min(Q(r-y if a>0 else r+y,abs(a)) for a,y in zip(der,vals) if a)
        assert t>0
        p,q=t.numerator,t.denominator
        h=primitive([q*u+p*k for u,k in zip(v,d)]+[q*r])
        assert h in seen
        nbr.add(h)
    return len(nbr)
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Replay requires assertions. Run Python without -O.")
    seen=set();tight=0;edges=0
    for rec in records:
        w=rec['point'];vs=orbit(w)
        assert len(vs)==rec['size'] and not vs.intersection(seen)
        seen.update(vs)
        loads=[sum(z*z for z,ij in zip(w,e) if i in ij) for i in range(6)]
        r=w[-1]
        # Ceiling to a millionth via integer arithmetic.
        cost=sum(1+math.isqrt(a*10**12-1) if a else 0 for a in loads)
        assert cost<=3000000*r
        if cost==3000000*r:
            assert all(4*a==r*r for a in loads) and w[-2]==0
            tight+=len(vs)
            tri=[0]*15
            for i in range(3):
                for a,b in product(range(2),repeat=2):
                    tri[e.index(tuple(sorted((2*i+a,2*((i+1)%3)+b))))]=1-2*b
            assert tuple(tri+[0,4]) in vs
            assert r==4
            sq=min(sum((u-v)**2 for u,v in zip(w,h)) for h in vs if h!=tuple(w))
            assert sq==6
            print("Tight orbit minimum squared separation",Q(sq,r*r))
        else:
            # A bound by sqrt(8), either directly by Cauchy on nonzero rows,
            # or by certified upward rounding.
            assert (sum(a>0 for a in loads)*sum(loads)<=8*r*r or
                    cost**2<=8*10**12*r*r)
    print('orbit union',len(seen),'tight',tight,flush=True)
    for i,rec in enumerate(records):
        n=check(rec['point'])
        print('orbit',i+1,'neighbors',n,flush=True)
        assert n==rec['neighbors']
        edges+=n*rec['size']
    print('undirected edges',edges//2,'PASS')
