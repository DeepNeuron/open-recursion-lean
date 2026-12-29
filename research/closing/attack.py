"""Independent sign-cube enumeration and four-state closed-walk LP attacks.
No Lean data files or local price estimates are used.
"""
from itertools import product,combinations
from fractions import Fraction
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def exact(n):
    # The pair at the origin is duplicated only for the open comparison.
    edges=[(2*i+j,(2*i+2+k)%(2*n)) for i in range(n) for j,k in product(range(2),repeat=2)]
    if n==4:edges.extend((2*i,2*i+1) for i in range(n))
    def design(es,bits):
        X=np.array([(1,)+x for x in product((-1,1),repeat=bits-1)],dtype=np.int16)
        return np.array([X[:,a]*X[:,b] for a,b in es])
    A=design(edges,2*n)
    H=np.array([[int(j in e) for j in range(2*n)] for e in edges],dtype=np.int16)
    radix=3 if n==3 else 2
    total=radix**len(edges)
    best=Fraction(1000);bestgap=best; ties=defects=0
    # Conditioning on the initial two bits also yields the free-end optimum.
    # Put the edge within pair zero at the outgoing end of the last page.
    split = edges.copy()
    for i in range(4*n-4,4*n):
        a, b = edges[i]
        split[i] = (a,b+2*n)
    if n==4:
        split[4*n] = (2*n,2*n+1)
    B=design(split,2*n+2)
    for p in range(0,total,8192):
        w=(np.arange(p,min(p+8192,total))[:,None]//(radix**np.arange(len(edges)))%radix).astype(np.int16)
        w=w-1 if radix==3 else w*2-1
        w=w[w.any(1)]
        closed=np.ptp(w@A,axis=1).astype(np.int64)
        opened=np.ptp(w@B,axis=1).astype(np.int64)
        assert (closed<=opened).all()
        gap=opened>closed
        m=(w*w)@H
        num=m.max(1)*closed**2;den=(w*w).sum(1)**2
        assert np.all(9*num>=16*den)
        ties+=int((9*num==16*den).sum())
        defects+=int(gap.sum())
        # The four-page denominator is constant. In the ternary grid
        # use the common multiple lcm(1,...,12)^2 for exact sorting.
        scale = 27720**2 if n==3 else 400
        assert (scale%den==0).all()
        rank=num*(scale//den)
        i=rank.argmin()
        best=min(best,Fraction(int(num[i]),int(den[i])))
        if gap.any():
            j=np.argmin(np.where(gap,rank,rank.max()+1))
            bestgap=min(bestgap,Fraction(int(num[j]),int(den[j])))
    print('exact',n,'pages',total-int(radix==3),'nonzero, floor',best,'ties',ties,
          'positive opening gaps',defects,'min among gaps',bestgap,flush=True)

pairs=list(product((-1,1),repeat=2))
states=list(product(range(4),repeat=3))
X=np.array([pairs[i]+pairs[j]+pairs[k] for i,j,k in states])
J=[e for e in combinations(range(6),2) if e!=(0,1)]
P=np.array([X[:,i]*X[:,j] for i,j in J]).T
def geometry(n):
    edges=[]
    for i in range(n):
        r=(i+1)%n
        labels=[2*i,2*i+1,2*r,2*r+1,2*n+2*i,2*n+2*i+1]
        edges+= [tuple(sorted((labels[a],labels[b]))) for a,b in J]
    assert len(set(edges))==len(edges)
    return edges,np.array([[int(i in e) for e in edges] for i in range(4*n)])

def extrema(w):
    # Max-plus matrix product, eliminating each pair of private signs first.
    transfers=(w.reshape(-1,len(J))@P.T).reshape(-1,4,4,4)
    out=[]
    for s in (-1,1):
        table=np.full((4,4),-np.inf)
        np.fill_diagonal(table,0)
        for Q in transfers:
            table=(table[:,:,None]+(s*Q).max(2)[None,:,:]).max(1)
        out.append((np.diag(table).max(),table.max()))
    return np.array(out).sum(0)/2

def check(n,count=8):
    edges,H=geometry(n)
    N=len(edges)
    # Fix each initial state (up to simultaneous global inversion), charge
    # a common constant, and constrain only paths returning to that state.
    rows=[];cols=[];vals=[];rhs=[]
    def add(c,v):
        rows.append(len(rhs));cols.append(c);vals.append(v)
    for k,(s,start) in enumerate(product((-1,1),range(2))):
        def pot(i,j):return N+1+(k*(n-1)+i)*4+j
        for i in range(n):
            for (l,r,_),row in zip(states,P):
                if (i==0 and l!=start) or (i==n-1 and r!=start):continue
                for j,v in enumerate(row):add(len(J)*i+j,s*v)
                if i:add(pot(i-1,l),1)
                if i+1<n:add(pot(i,r),-1)
                else:add(N,s)
                rhs.append(int(i+1==n))
    A=coo_matrix((vals,(rows,cols)),shape=(len(rhs),N+1+16*(n-1))).tocsr()
    rng=np.random.default_rng(213+n)
    best=0;low=1000;gaps=0
    for _ in range(count):
        c=rng.normal(size=N)
        for step in range(5):
            opt=linprog(-np.pad(c,(0,A.shape[1]-N)),A_ub=A,b_ub=rhs,bounds=(None,None))
            assert opt.success
            w=opt.x[:N]
            closed,opened=extrema(w)
            assert 0<closed<=1+1e-7 and closed<=opened+1e-7
            m=H@(w*w)
            L=np.sqrt(m).sum()/closed
            rho=4*m.max()*closed**2/(w@w)**2
            best=max(best,L);low=min(low,rho);gaps+=int(opened>closed+1e-7)
            c=w*(H.T@(1/np.sqrt(np.maximum(m,1e-12))))
    print(f'LP pages={n} signs={4*n} solves={5*count} max_L={best:.9f} min_score={low:.9f} gaps={gaps}',flush=True)
    assert low>=16/9-1e-7 and best<=3+1e-7

def verify():
    rng=np.random.default_rng(801)
    for n in (3,4):
        edges,H=geometry(n)
        signs=1-2*((np.arange(1<<(4*n))[:,None]>>np.arange(4*n))&1)
        A=np.array([signs[:,i]*signs[:,j] for i,j in edges])
        for _ in range(12):
            w=rng.integers(-3,4,len(edges))
            y=w@A
            assert np.ptp(y)/2==extrema(w)[0] and y.sum()==0
            assert (y@y)==len(y)*(w@w)
            for i,v in enumerate(H@(w*w)):
                assert ((y-y[np.arange(len(y))^(1<<i)])**2).sum()==4*len(y)*v
    print('24 full-cube checks passed',flush=True)
def gates():
    # Check the reduction to cyclic independent sets by enumerating all
    # sign assignments separately from the dynamic program for the path.
    count = 0
    for n in range(3,8):
        s = np.array(list(product((-1,1),repeat=2*n)),dtype=np.int16)
        a,b = s[:,::2], s[:,1::2]
        gates = ((a+b)*np.roll(a-b,-1,axis=1)//4)
        rows = np.unique(gates,axis=0)
        assert not np.any(rows*np.roll(rows,1,axis=1))
        w = np.array(list(product(range(-2,3),repeat=n)),dtype=np.int16)
        w = w[w.any(1)]
        def path(y):
            a,b = 0,0
            for x in y.T:
                a,b = b,np.maximum(b,a+x)
            return b
        y = abs(w)
        opt = np.maximum(path(y[:,1:]),y[:,0]+path(y[:,2:-1]))
        for chunk in np.array_split(np.arange(len(w)),32):
            values = w[chunk]@rows.T
            assert np.all(values.max(1)==opt[chunk]) and np.all(values.min(1)==-opt[chunk])
        q = w.astype(np.int64)**2
        peak = (q+np.roll(q,1,axis=1)).max(1)
        assert (2*peak*opt**2*n**2 >= ((n-1)*q.sum(1))**2).all()
        count += len(w)
    print('weighted gates',count,'nonzero signed lists passed',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    verify();gates()
    exact(3);exact(4)
    for n in (3,4,5,6,8,12,16):check(n)
