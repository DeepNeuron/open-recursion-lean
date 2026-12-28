"""Physical-state replay. No coefficient propagation or optimization imports."""
from fractions import Fraction
import json
import numpy as np


def inputs(n):
    return 1-2*((np.arange(1<<n,dtype=np.int64)[:,None]>>np.arange(n))&1)


def walsh(y):
    a = y.copy()
    h = 1
    while h<len(y):
        r = a.reshape(-1,2,h)
        x,z = r[:,0].copy(),r[:,1].copy()
        r[:,0],r[:,1] = x+z,x-z
        h *= 2
    assert not (a%len(y)).any()
    return {i:int(k)//len(y) for i,k in enumerate(a) if k}


def replay(row):
    n,g,t = row['n'],row['g'],row['t']
    assert n in (6,8,10,12) and g in (-1,0,1) and 1<=t<=4
    P,A = (np.asarray(row[k],dtype=np.int64) for k in ('P','A'))
    assert A.shape==P.shape==(n,n)
    assert np.all(abs(P[np.arange(n),(np.arange(n)+2)%n])==1)
    assert np.count_nonzero(P)==n
    assert abs(A).max()<=1002 and abs(A).sum(1).max()<=(13000 if t==2 else 10)
    if 'twist' in row:
        assert [int(np.prod(P[np.arange(k,n,2),(np.arange(k,n,2)+2)%n]))
                for k in [0,1]]==row['twist']
    x = inputs(n)
    signs = x[:,:,None]*x[:,None,:]
    q = np.zeros_like(signs)
    for _ in range(t):
        q = P*signs+(A*signs+g*q)@q
    f = q.sum((1,2))
    assert abs(f).max()<=n*72876
    spectrum = walsh(f)
    assert {i.bit_count() for i in spectrum}<={0,2}
    var = sum(c*c for i,c in spectrum.items() if i)
    assert var==row['S'] and int(f@f)==len(f)*(var+spectrum.get(0,0)**2)
    peak = 0
    for i in range(n):
        diff = f-f[np.arange(len(f))^(1<<i)]
        assert not (diff%2).any()
        diff //= 2
        load = sum(c*c for k,c in spectrum.items() if k&(1<<i))
        assert int(diff@diff)==len(f)*load
        if row["case"]=="balanced":
            assert n*load>=var
        peak = max(peak,load)
    lo,hi = int(f.min()),int(f.max())
    assert (peak,lo,hi)==(row['D'],row['lo'],row['hi'])
    raw = Fraction(4*peak*max(abs(lo),abs(hi))**2,var**2)
    centered = Fraction(peak*(hi-lo)**2,var**2)
    assert str(raw)==row['raw'] and str(centered)==row['centered']
    assert centered>=Fraction(16,9)
    live = sum(any(k&(1<<i) for k in spectrum) for i in range(n))
    # Count connected components of the observable's nonzero pair graph.
    remaining = set(range(n))
    sizes = []
    while remaining:
        block = {remaining.pop()}
        for _ in range(n):
            for i in list(remaining):
                if any(((1<<i)|(1<<j)) in spectrum for j in block):
                    remaining.remove(i)
                    block.add(i)
        if len(block)>1:
            sizes.append(len(block))
    assert sum(sizes)==live
    print(row['case'],n,t,g,live,raw,centered,sorted(sizes,reverse=True))


if __name__=='__main__':
    print("case n t gain active raw centered components")
    rows = []
    for name in ['cases','dense']:
        with open(name+'.jsonl') as f:
            rows.extend(json.loads(line) for line in f)
    assert len(rows)==49
    for row in rows:
        replay(row)
    # Deliberately miswire the two first-tick channels. Disjoint endpoints
    # create a forbidden fourth-order term with coefficient -1.
    x = inputs(6)
    bad = (x[:,0]*x[:,2])*(-x[:,1]*x[:,3])
    assert walsh(bad)=={15:-1}
    print("miswired control detected, degree four")
