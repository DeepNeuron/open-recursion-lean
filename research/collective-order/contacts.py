"""Six-site contact certificates for arbitrary many exterior inputs."""
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
from math import gcd
from pathlib import Path
import json
import sys
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'recurrent-rings'))
import six


def contacts():
    t = []
    for i,j in six.EDGES:
        t.append(0 if i//2==j//2 else (-1)**(j if j//2==i//2+1 else i))
    T = np.array(t+[0],dtype=np.int64)
    active = six.G@T==4
    A = six.G[active]
    X = np.vstack([six.X,six.X])[active]
    # The other 24 contacts are their negatives.
    assert len(A)==24 and np.array_equal(X.T@X,24*np.eye(6,dtype=int))
    assert np.all(A.sum(0)==8*T)
    return T,A,X


def even(T,A):
    V = six.directions(-A,False)
    assert sorted(map(tuple,V))==sorted(map(tuple,six.directions(-A,True)))
    # Delta = -dot(v,T)/3 on each direction.
    vals = set()
    for v in V:
        w = list(map(int,v))
        h = -sum(a*int(b) for a,b in zip(w,T))
        assert h>0
        vals.add(Fraction(9*sum(a*a for a in w),h*h))
    assert max(vals)==Fraction(27,4)
    print('tangent directions',len(V),'maximum',max(vals))
    # Second route via the complete box vertices from the previous PR.
    count = 0
    with open(Path(six.__file__).with_name('vertices.jsonl')) as f:
        for line in f:
            o = six.orbit(np.array(json.loads(line)['point'],dtype=np.int64))
            P = np.frombuffer(b''.join(o),dtype='<i2').reshape(-1,17).astype(np.int64)
            h = 4*P[:,:16]-P[:,16,None]*T
            # 4r times the displacement, with 4r*delta = -h.T/3.
            assert abs(h).max()<=1000
            assert np.all(h@T<=0) and np.all(4*(h*h).sum(1)<=3*(h@T)**2)
            count += len(o)
    assert count==323112
    print('vertex cross-check',count)
    return vals


def odd(X):
    # Every extreme ray in a sign chamber annihilates at least five
    # independent forms. Enumerate all five-row nullspaces by cofactors.
    rows = [tuple(map(int,x)) for x in X]
    @lru_cache(None)
    def det(indices,cols):
        if not cols:
            return 1
        i = indices[0]
        return sum((-1)**k*rows[i][c]*det(indices[1:],cols[:k]+cols[k+1:])
                   for k,c in enumerate(cols))

    rays = set()
    selected = 0
    for I in combinations(range(24),5):
        selected += 1
        v = tuple((-1)**j*det(I,tuple(k for k in range(6) if k!=j)) for j in range(6))
        d = gcd(*v)
        if not d:
            continue
        if next(k for k in v if k)<0:
            d = -d
        rays.add(tuple(a//d for a in v))
    det.cache_clear()
    vals = set()
    for v in rays:
        a = sum(abs(sum(i*j for i,j in zip(x,v))) for x in rows)
        vals.add(Fraction(24**2 * sum(i*i for i in v),a**2))
    assert max(vals)==Fraction(9,4)
    print('five-row choices',selected,'lines',len(rays),'maximum',max(vals))
    return vals


if __name__=='__main__':
    T,A,X = contacts()
    out = {label: [(v.numerator,v.denominator) for v in sorted(vals)]
           for label,vals in [('even',even(T,A)),('odd',odd(X))]}
    with open('contact-ratios.json','w') as f:
        json.dump(out,f)
        f.write('\n')
