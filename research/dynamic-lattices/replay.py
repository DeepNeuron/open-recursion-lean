"""Direct cube verification without the conditional tables or edge-load formula."""
import json
from fractions import Fraction
import numpy as np


def replay(item):
    # Six corner labels per cell, with a shared terminal on either side.
    field = np.zeros(1<<20,dtype=np.int64)
    inputs = np.arange(len(field),dtype=np.int32)
    assert item['right'] in [1,2] and len(item['weights'])==4
    for i,w in enumerate(item['weights']):
        assert len(w)==12 and all(type(c)==int and abs(c)<=10000 for c in w)
        a,b,c,d = range(4+4*i,8+4*i)
        end = (i+1)%4
        corners = [i,end,a,b,c,d] if item['right']==1 else [i,a,end,b,c,d]
        # Independent expansion as products between different axis pairs.
        x = [1-2*((inputs>>j)&1) for j in corners]
        for j,offset in [(0,0),(1,4),(2,8),(3,10)]:
            for k in range(2 if j<2 else 4,6):
                field += w[offset+k-(2 if j<2 else 4)]*x[j]*x[k]
    assert field.sum()==0
    R = int(abs(field).max())
    S = int(field@field)
    D = 0
    for j in range(20):
        pairs = field.reshape(-1,2,1<<j)
        diff = (pairs[:,0,:]-pairs[:,1,:]).ravel()
        assert not np.any(diff%2)
        diff //= 2
        D = max(D,2*int(diff@diff))
    assert (R,S,D)==(item['R'],len(field)*item['S'],len(field)*item['D'])
    score = Fraction(4*len(field)*D*R**2,S**2)
    assert str(score)==item['score'] and score>=Fraction(16,9)
    print(item['right'],item['twist'],item['label'],f"{float(score):.8f}",
          int((abs(field)==R).sum()),np.count_nonzero(item['weights']))


if __name__=='__main__':
    with open("snapshots.jsonl") as f:
        rows = [json.loads(line) for line in f]
    assert len({(r['right'],r['twist'],r['label']) for r in rows})==len(rows)==28
    print("right twist case score contacts nonzero")
    for item in rows:
        replay(item)
