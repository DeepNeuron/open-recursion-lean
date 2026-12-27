"""Independent exact checks on physical inputs and optional sign census."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json
import sys


def check(n, w, label, irregular=True):
    edges = list(combinations(range(n), 2))
    assert len(w) == len(edges) and all(type(a) is int for a in w)
    W = [[0]*n for _ in range(n)]
    for (i,j),a in zip(edges,w):
        W[i][j] = W[j][i] = a
    if irregular:
        assert len({tuple(sorted(map(abs,row))) for row in W}) == n
    S = sum(a*a for a in w)
    d = [sum(a*a for a in row) for row in W]
    D = max(d)
    p = sum(a*a for a in d)
    l = sum(a**4 for a in w)
    h = [sum(a*b for a,b in zip(W[i],W[j])) for i,j in edges]
    H = sum(a*a for a in h)
    T = sum(a*b for a,b in zip(w,h))
    assert sum(d) == 2*S and T*T <= S*H

    def eval_at(x):
        return sum(a*x[i]*x[j] for a,(i,j) in zip(w,edges))

    states = list(product([-1,1],repeat=n))
    g = {x:eval_at(x) for x in states}
    m = [Q(sum(y**k for y in g.values()),2**n) for k in range(1,5)]
    assert m == [0,S,2*T,3*S*S-3*p+4*l+6*H]
    low,high = min(g.values()),max(g.values())
    width = high-low
    # Test the actual peak-site decomposition, including the optimal offset.
    for i in range(n):
        row = [y-g[x[:i]+(-x[i],)+x[i+1:]] for x,y in g.items()]
        assert sum(v*v for v in row) == 4*d[i]*2**n
        assert sum(map(abs,row))**2 >= 2*d[i]*4**n
        assert all(abs(2*y-v-high-low)+abs(v)<=width for y,v in zip(g.values(),row))
    assert width**2*S >= 4*(3*S*S-3*p+4*l+2*H)
    score = Q(D*width**2,S*S)
    # Weighted variance under masses g^4, evaluated without rounding.
    m4, m5, m6 = [sum(y**k for y in g.values()) for k in (4,5,6)]
    sixth = Q(4*D*(m4*m6-m5*m5), S*S*m4*m4)
    assert sixth <= score
    if '--retained' in sys.argv and label in ('seed','optimized','perturbed'):
        assert sixth > Q(16,9), (label, sixth, w)
    K = Q(S*S,l)
    cut = Q(n*min(sum(a*a for a,(i,j) in zip(w,edges) if x[i]!=x[j])
                  for x in states[1:-1]),S)
    triangles = [W[i][j]*W[j][k]*W[k][i] for i,j,k in combinations(range(n),3)]
    neg = sum(t<0 for t in triangles)
    pos = sum(t>0 for t in triangles)
    if irregular:
        assert cut>0 and neg>0 and pos>0
    group = 'concentrated' if K<=12 else ('two-step' if 12*l+6*H>=S*S else 'outside')
    if n<=9 and group!='outside':
        assert score>=Q(16,9) and (n in (6,9) or min(d)==0 or score>Q(16,9))
    if 27*D>=10*S:
        assert score>Q(16,9)
    print(f'{n:2} {label:14} {group:12} {float(K):7.3f} {float(cut):6.3f} '
          f'{neg:3}/{pos:<3} {float(score):10.6f} {float(sixth):10.6f}')
    assert score>=Q(16,9), (label,score,w)
    return width,score,cut,group


def census(n, weights, expected, ties):
    # Fresh evaluation in binary order, fixing x_0 rather than x_(n-1).
    # All products and partial sums are integers of magnitude below 2^53.
    import numpy as np
    edges = list(combinations(range(n),2))
    states = [(1,*x) for x in product([-1,1],repeat=n-1)]
    A = np.array([[a*x[i]*x[j] for x in states] for a,(i,j) in zip(weights,edges)],float)
    k = len(edges)-n+1
    base = A[:n-1].sum(axis=0)
    count = 0
    for start in range(0,2**k,4096):
        bits = (np.arange(start,start+4096)[:,None]>>np.arange(k)) & 1
        widths = np.ptp((1.-2*bits)@A[n-1:]+base,axis=1)
        assert min(widths)>=expected
        count += int(sum(widths==expected))
    assert count==ties


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print(' n source         profile            K    cut   -/+        score      sixth')
    tri = [0 if i//2==j//2 else (-1)**(j if j//2==i//2+1 else i)
           for i,j in combinations(range(6),2)]
    assert check(6,tri,'triangle',False)[1]==Q(16,9)
    rows = Path('signs.txt').read_text().splitlines()
    assert len(rows)==6
    for line,(n,index) in zip(rows,product((7,8),range(3))):
        a,b,count,width,code,ties = map(int,line.split())
        assert (a,b)==(n,index) and 0<=code<count==2**((n-1)*(n-2)//2)
        # Independent reconstruction of Fibonacci gaps 0101001.
        x = [0,1,3,4,6,7,8,10][:n]
        weights = [10000//(q-p+(0,2,5)[index])**2 for p,q in combinations(x,2)]
        signed = [(-v if (code<<(n-1))>>j & 1 else v) for j,v in enumerate(weights)]
        assert check(n,signed,'Fibonacci'+str(index))[0]==width
        if '--census' in sys.argv:
            census(n,weights,width,ties)
    candidates = Path('candidates.jsonl').read_text().splitlines()
    if '--retained' in sys.argv:
        assert len(candidates)==32
    for line in candidates:
        a = json.loads(line)
        _,score,cut,group = check(a['n'],a['weights'],a['stage'])
        assert score==Q(a['score']) and cut>=1 and group==a['group']
