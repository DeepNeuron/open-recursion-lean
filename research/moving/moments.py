"""Cross-check incident-row loads against actual flips on the full cube."""
from itertools import combinations
from fractions import Fraction
import numpy as np

def check(pages):
    m=len(pages)
    n=4*m+2
    order=np.arange(1<<n)
    X=1-2*((order[None,:]>>np.arange(n)[:,None])&1)
    y=np.zeros(1<<n,dtype=np.int64)
    W=np.zeros((n,n),dtype=np.int64)
    for i,w in enumerate(pages):
        labels=[2*i,2*i+1,2*i+2,2*i+3,2*m+2+2*i,2*m+3+2*i]
        y+=w[-1]
        for a,(j,k) in zip(w,combinations(labels,2)):
            y+=a*X[j]*X[k]
            W[j,k]+=a
            W[k,j]+=a
    loads=(W**2).sum(1)
    d=y.size
    assert y.sum()==d*sum(w[-1] for w in pages)
    assert 2*((y-y.sum()//d)**2).sum()==d*loads.sum()
    for j in range(n):
        assert ((y-y[order^(1<<j)])**2).sum()==4*d*loads[j]
    return y,loads

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    A=np.zeros((3,16),dtype=np.int64)
    A[0,[10,12]]=[1,-1]
    A[1,[0,1,2,5,6,9]]=[1,-1,-1,-1,-1,-1]
    A[2,[3,7]]=[1,-1]
    y,L=check(A)
    assert y.min()==-4 and y.max()==4
    assert sorted(L[L>0])==[2,2,4,4,4,4]
    assert Fraction(int(L.max()*np.ptp(y)**2),int((L.sum()//2)**2))==Fraction(64,25)
    print('active path: rho=64/25, unscaled loads',list(map(int,L)))
    rng=np.random.default_rng(1612)
    for m,count in [(2,50),(3,40),(4,8)]:
        for i in range(count):
            A=rng.integers(-9,10,(m,16))
            if i%2==0:A[1:,0]=-A[:-1,9]
            check(A)
        print('matched all flips, mean and variance:',count,'paths of',4*m+2,'signs')
