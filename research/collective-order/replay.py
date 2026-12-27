"""Standard library only. All inputs, physical flips, exact cuts, bridge controls."""
from itertools import combinations, product
from fractions import Fraction
import json


def check(n,w):
    edges = list(combinations(range(n),2))
    assert len(w)==len(edges)
    f = [sum(c*x[i]*x[j] for c,(i,j) in zip(w,edges))
         for x in product([1,-1],repeat=n)]
    assert sum(f)==0
    S = Fraction(sum(y*y for y in f),len(f))
    assert S==sum(c*c for c in w)>0
    D = max(Fraction(sum((y-f[k^(1<<i)])**2 for k,y in enumerate(f)),4*len(f))
            for i in range(n))
    cut = min(sum(c*c for c,(i,j) in zip(w,edges) if x[i]!=x[j])
              for x in product([1,-1],repeat=n) if 0<sum(t<0 for t in x)<n)
    assert cut>0
    return D*(max(f)-min(f))**2/S**2,n*cut/S,min(f),max(f)


def verify_symmetry(n,w,gens,signs):
    coeff = dict(zip(combinations(range(n),2),w))
    reached = [0]
    for i in reached:
        for g,s in zip(gens,signs,strict=True):
            assert sorted(g)==list(range(n))
            if g[i] not in reached:
                reached.append(g[i])
            for j in range(i+1,n):
                assert coeff[tuple(sorted((g[i],g[j])))]==(-1)**(s[i]^s[j])*coeff[i,j]
    assert len(reached)==n
    score,cut,lo,hi = check(n,w)
    print('symmetric',n,score,cut,lo,hi)
    return score


def controls():
    seven = [(-4,-1,2)[min(j-i,7-j+i)-1] for i,j in combinations(range(7),2)]
    assert verify_symmetry(7,seven,[[1,2,3,4,5,6,0]],[[0]*7])==Fraction(864,343)
    eight = [-2,0,0,-1,-1,-1,1,0,0,1,1,-1,1,-2,-1,1,-1,-1,-1,1,1,1,-2,0,0,0,0,-2]
    assert verify_symmetry(8,eight,[[1,0,3,2,5,4,7,6],[4,5,6,7,2,3,0,1]],
                           [[0,0,0,0,1,1,1,1],[0]*8])==2
    for n in (7,8):
        k = n-6
        for m in (1,16,1024,65536):
            w = []
            for i,j in combinations(range(n),2):
                if j>=6:
                    w.append(int(i==0))
                elif i//2==j//2:
                    w.append(0)
                else:
                    w.append(m*(-1)**(j if j//2==i//2+1 else i))
            score,cut,lo,hi = check(n,w)
            assert hi==-lo==4*m+k
            assert score==Fraction(4*(4*m*m+k)*(4*m+k)**2,(12*m*m+k)**2)>Fraction(16,9)
            print('bridge',n,m,score,cut)


if __name__=='__main__':
    controls()
    with open('candidates.jsonl') as f:
        rows = [json.loads(line) for line in f]
    assert {(r['n'],r['mode'],r['threshold']) for r in rows}==set(
        product((7,8),('support','direct'),(0,0.25,1)))
    for r in rows:
        score,cut,lo,hi = check(r['n'],r['weights'])
        assert str(score)==r['score'] and str(cut)==r['cut'] and cut>=r['threshold']
        assert score>Fraction(16,9)
        print(r['n'],r['mode'],r['threshold'],score,cut,lo,hi)
