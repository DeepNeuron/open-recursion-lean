"""Exhaustive local sign controls, independent of double description."""
from itertools import combinations, product
from collections import Counter

edges = [(j,k) for j,k in combinations(range(6),2) if j//2 != k//2]
signs = [-1,1]
states = list(product(signs,repeat=6))
monomials = [[x[j]*x[k] for j,k in edges] for x in states]


def profile(w,right):
    # Retain both global orientations and both output signs.
    values = [sum(a*b for a,b in zip(row,w)) for row in monomials]
    blocks = [[y for x,y in zip(states,values) if x[0]*x[right]==t] for t in signs]
    H4 = sum(max(b)-min(b) for b in blocks)
    B4 = sum(abs(f(blocks[0])-f(blocks[1])) for f in (max,min))
    return H4,B4,max(map(abs,values))


for right in (1,2):
    counts = Counter()
    for w in product(signs,repeat=12):
        h,b,r = profile(w,right)
        # S=12, sqrt(D)=2, lambda=0 or 1/2. Test (1) or (2).
        assert 48 <= 3*h + (b if right==2 else 0)
        assert r>=4
        counts['radius four'] += int(r==4)
        counts['tight corrected'] += int(48==3*h+(b if right==2 else 0))
        counts['fails uncorrected'] += int(48>3*h)
    print(right,dict(counts))
    assert counts['radius four']==64

# A direct terminal edge defeats H alone and saturates the high-price bound.
assert profile([1]+[0]*11,2)==(0,4,1)
# A triangle requires the split when the test direct coefficient is small.
w = [int(set(e)<={0,2,4}) for e in edges]
assert profile(w,2)==(4,4,3)
print("direct and triangle controls passed")
