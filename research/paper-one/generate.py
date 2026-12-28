"""Untrusted hints. Lean checks a cone cover, not the generating algorithm.
Run with Python 3.12, NumPy >=2 and SymPy. Uses the original representative list.
"""
from pathlib import Path
import sys, json, math
from collections import deque
import numpy as np
from sympy import Matrix

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'research/recurrent-rings'))
from six import EDGES, G, primitive

OUT = ROOT/'math/OpenRecursionMath/SixData'
OUT.mkdir(exist_ok=True)
REPS=[np.array(t['point'],dtype=np.int64) for t in map(json.loads,
     (ROOT/'research/recurrent-rings/vertices.jsonl').read_text().splitlines())]
# Put the defining triangle itself in slot 11.
def triangle():
    return np.array([0 if i//2==j//2 else (-1)**(j if j//2==i//2+1 else i)
        for i,j in EDGES]+[0,4],dtype=np.int64)
REPS[11]=triangle()
def action(g):
    if g<5:
        p=list(range(6))
        p[g],p[g+1]=p[g+1],p[g]
        return [EDGES.index(tuple(sorted((p[i],p[j])))) for i,j in EDGES]+[15],[1]*16
    if g<11:
        return list(range(16)),[(-1 if g-5 in e else 1) for e in EDGES]+[1]
    return list(range(16)),[-1]*16
OPS=[action(g) for g in range(12)]
def all_images():
    # Tag = 26 * word + seed. Base 13 stores one plus each generator.
    paths={}
    for s,w in enumerate(REPS):
        t=tuple(map(int,w[:16]*(840//w[-1])))
        paths[t]=s
        q=deque([t])
        while q:
            x=q.popleft()
            for g,(p,b) in enumerate(OPS):
                y=tuple(x[i]*m for i,m in zip(p,b))
                if y not in paths:
                    paths[y]=s+26*(13*(paths[x]//26)+g+1)
                    q.append(y)
        print('Orbit',s,len(paths),flush=True)
    return paths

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
    while len(used)<len(M):
        D=V@M.T
        k=min(sorted(set(range(len(M)))-used),key=lambda j:int((D[:,j]<0).sum())*int((D[:,j]>0).sum()))
        a=D[:,k]
        pos,neg=np.flatnonzero(a>0),np.flatnonzero(a<0)
        rows=(D==0).astype(np.int64)@np.array([1<<j if j in used else 0 for j in range(len(M))],dtype=np.int64)
        index=[int.from_bytes(np.packbits(D[:,j]==0,bitorder="little").tobytes(),"little") for j in range(len(M))]
        new=[]
        for i in neg:
            for j in pos[np.bitwise_count(rows[pos]&rows[i])>=14]:
                common=int(rows[i]&rows[j])
                hits=-1
                while common:
                    hits &= index[(common & -common).bit_length()-1]
                    common &= common-1
                if hits.bit_count()==2:
                    new.append(a[j]*V[i]-a[i]*V[j])
        Z=primitive(np.array(new,dtype=np.int64).reshape(-1,16))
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
        y=840*(v*rates[k]+d*gap[k])
        den=r*rates[k]
        assert (y%den==0).all()
        tags.append(paths[tuple(y//den)])
    data.append(tags)
    path=OUT/('cone%02d.txt'%s)
    path.write_text('\n'.join(' '.join(map(str,row)) for row in data)+'\n')
    print(path.name,len(tags),path.stat().st_size,flush=True)

if __name__=='__main__':
    paths=all_images()
    assert len(paths)==323112
    for s in [5]+[k for k in range(len(REPS)) if k!=5]:
        build(s,REPS[s],paths)
    tight=sorted(k for k,v in paths.items() if v%26==11)
    assert len(tight)==960
    (OUT/'tight.txt').write_text(' '.join(str(paths[k]) for k in tight)+'\n')
    rank={v:i for i,v in enumerate(tight)}
    (OUT/'moves.txt').write_text(''.join(' '.join(str(rank[tuple(
        x[i]*m for i,m in zip(p,b))]) for p,b in OPS)+'\n' for x in tight))
