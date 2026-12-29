"""Untrusted local direction hints. See README.md for the checker contract."""
from itertools import combinations, permutations, product
from pathlib import Path
import math
import numpy as np
from sympy import Matrix

HERE=Path(__file__).resolve().parent
OUT=HERE.parents[1]/'math/OpenRecursionMath/MoveData'
SEEDS=np.loadtxt(HERE/'center.txt',dtype=np.int64)
X=np.array([(1,)+x for x in product((1,-1),repeat=5)])
E=list(combinations(range(6),2))
A=np.stack([X[:,i]*X[:,j] for i,j in E]+[X[:,0],-X[:,1]],axis=1)
G=np.vstack([A,-A])
G[32:,-1]*=-1
G=np.c_[G,-np.tile(X[:,2]*X[:,3],2)]
SCALE=80313433200
def operations():
    for p in [(1,0,2,3,4,5),(0,1,3,2,4,5),(0,1,2,3,5,4),(2,3,0,1,4,5)]:
        yield [E.index(tuple(sorted((p[a],p[b])))) for a,b in E]+([15,17,16] if p[0]==2 else [15,16,17]),[1]*18
    for i in range(6):
        yield list(range(18)),[(-1 if i in e else 1) for e in E]+[1,(-1 if i<2 else 1),(-1 if 2<=i<4 else 1)]
    yield list(range(18)),[-1]*16+[1,1]

def all_images():
    paths={}
    ops=list(operations())
    for i,w in enumerate(SEEDS):
        x=tuple(map(int,w[:-1]*(SCALE//w[-1])))
        paths[x]=i
        q=[x]
        for v in q:
            for g,(p,a) in enumerate(ops):
                u=tuple(v[j]*b for j,b in zip(p,a))
                if u not in paths:
                    paths[u]=i+638*(12*(paths[v]//638)+1+g)
                    q.append(u)
    assert len(paths)==511802 and max(paths.values()) < 638*12**24
    return paths

def primitive(rows):
    return rows//np.gcd.reduce(rows,axis=1)[:,None]

def pack(row):
    assert max(map(abs,row))<128
    return sum((int(x)+128)<<(8*i) for i,x in enumerate(row))

def build(s,w,paths):
    v,r=w[:-1],w[-1]
    gap=r-G@v
    M=-G[gap==0]
    ids=list(Matrix(M.T.tolist()).rref()[1])
    inv=Matrix(M[ids].tolist()).inv()
    scale=math.lcm(*(int(t.q) for t in inv))
    V=primitive(np.array((inv.T*scale).tolist(),dtype=np.int64))
    data=[[pack(row) for row in M[ids]],[pack(row) for row in V]]
    used=set(ids)
    pairs=0
    diag=np.diag(M[ids]@V.T)
    assert (321253732800%diag==0).all(),diag
    while len(used)<len(M):
        D=V@M.T
        k=min(sorted(set(range(len(M)))-used),key=lambda j:int((D[:,j]<0).sum())*int((D[:,j]>0).sum()))
        a=D[:,k]
        pos,neg=np.flatnonzero(a>0),np.flatnonzero(a<0)
        rows=(D==0).astype(np.int64)@np.array([1<<j if j in used else 0 for j in range(len(M))],dtype=np.int64)
        index=[int.from_bytes(np.packbits(D[:,j]==0,bitorder="little").tobytes(),"little") for j in range(len(M))]
        new=[]
        pairs+=len(pos)*len(neg)
        for i in neg:
            for j in pos[np.bitwise_count(rows[pos]&rows[i])>=16]:
                common=int(rows[i]&rows[j])
                hits=-1
                while common:
                    hits &= index[(common & -common).bit_length()-1]
                    common &= common-1
                if hits.bit_count()==2:
                    new.append(a[j]*V[i]-a[i]*V[j])
        Z=primitive(np.array(new,dtype=np.int64).reshape(-1,18))
        V=np.concatenate((Z,V[a>=0]))
        data.append([pack(M[k])]+list(map(pack,Z)))
        used.add(k)
    tags=[]
    for d in V:
        rates=G@d
        k=-1
        for j in np.flatnonzero(rates>0):
            if k<0 or gap[j]*rates[k]<gap[k]*rates[j]:
                k=j
        y=SCALE*(v*rates[k]+d*gap[k])
        den=r*rates[k]
        assert (y%den==0).all()
        tags.append(paths[tuple(y//den)])
    data.append(tags)
    print('cone',s,'directions',len(tags),'pairs',pairs,flush=True)
    return '\n'.join(' '.join(map(str,row)) for row in data)+'\n'
