"""Direct sign-cube checks and a separate max-plus path formulation.
No representative, price or certificate data are used.
"""
from itertools import combinations, product
from fractions import Fraction
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def grid():
    # u -- (a,b) -- (c,d) -- v, plus one private sign at the center.
    # Every central edge, all four outer spokes. Fix a by global inversion.
    edges=[(0,4),(1,4),(2,5),(3,5)]+list(combinations([0,1,2,3,6],2))
    X=np.array([(1,)+x for x in product([-1,1],repeat=6)])
    A=np.array([X[:,i]*X[:,j] for i,j in edges])
    H=np.array([[int(j in e) for j in range(7)] for e in edges])
    n=both=0
    best=Fraction(10**6)
    min_live=best
    for start in range(0,3**14,16384):
        w=(np.arange(start,min(start+16384,3**14))[:,None]//(3**np.arange(14)))%3-1
        w=w[np.any(w!=0,axis=1)]
        width=np.ptp(w@A,axis=1)
        load=(w*w)@H
        num=width**2*load.max(1)
        den=(w*w).sum(1)**2
        assert np.all(9*num>=16*den)
        j=(num/den).argmin()
        best=min(best,Fraction(int(num[j]),int(den[j])))
        # Demand both terminal branches and a direct edge crossing the two interfaces.
        live=np.any(w[:,:2]!=0,1)&np.any(w[:,2:4]!=0,1)&np.any(w[:,[5,6,8,9]]!=0,1)
        if live.any():
            j=np.where(live,num/den,np.inf).argmin()
            min_live=min(min_live,Fraction(int(num[j]),int(den[j])))
        n+=len(w)
        both+=int(live.sum())
    print('integer grid',n,'min',best,'live',both,'live min',min_live,flush=True)

def search(m,trials=12,steps=6):
    # Full four states per shared pair. Private signs are enumerated locally.
    pairs=list(product((-1,1),repeat=2))
    states=list(product(range(4),repeat=3))
    n=4*m+2
    J=list(combinations(range(6),2))
    panels=[]
    edges=[]
    for i in range(m):
        labels=[2*i,2*i+1,2*i+2,2*i+3,2*m+2+2*i,2*m+3+2*i]
        # Store a shared edge once on the earlier side.
        loc=J if not i else J[1:]
        edges.extend([(labels[j],labels[k]) for j,k in loc])
        X=np.array([pairs[l]+pairs[r]+pairs[p] for l,r,p in states])
        panels.append(np.array([X[:,j]*X[:,k] for j,k in loc]).T)
    N=len(edges)
    H=np.array([[int(i in e) for e in edges] for i in range(n)])
    def pot(s,i,j):return N+1+4*(s*(m-1)+i)+j
    rows=[];cols=[];vals=[];rhs=[]
    def add(c,v):
        rows.append(len(rhs));cols.append(c);vals.append(v)
    for s,pm in enumerate((-1,1)):
        off=0
        for i,P in enumerate(panels):
            for (l,r,p),row in zip(states,P):
                for j,v in enumerate(row):add(off+j,pm*v)
                if i:add(pot(s,i-1,l),1)
                if i+1<m:add(pot(s,i,r),-1)
                else:add(N,pm)
                rhs.append(int(i+1==m))
            off+=P.shape[1]
    A=coo_matrix((vals,(rows,cols)),shape=(len(rhs),N+1+8*(m-1))).tocsr()
    rng=np.random.default_rng(1200+m)
    best=0;low=10
    for _ in range(trials):
        obj=rng.normal(size=N)
        for j in range(steps):
            opt=linprog(-np.pad(obj,(0,A.shape[1]-N)),A_ub=A,b_ub=rhs,bounds=(None,None))
            assert opt.success
            w=opt.x[:N]
            # Recompute both extrema without looking at the solver's auxiliary variables.
            hi=lo=np.zeros(4)
            off=0
            for P in panels:
                W=(P@w[off:off+P.shape[1]]).reshape(4,4,4)
                hi=(hi[:,None,None]+W).max((0,2))
                lo=(lo[:,None,None]+W).min((0,2))
                off+=P.shape[1]
            radius=(max(hi)-min(lo))/2
            assert 0<radius<=1+1e-7
            mass=H@(w*w)
            best=max(best,np.sqrt(mass).sum()/radius)
            low=min(low,4*mass.max()*radius**2/(w@w)**2)
            obj=w*(H.T@(1/np.sqrt(np.maximum(mass,1e-12))))
    assert best<3+1e-7 and low>16/9-1e-7
    print(f'LP pages={m} signs={n} solves={steps*trials} max_L={best:.9f} min_score={low:.9f}',flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    grid()
    for m in [3,4,6,12,24]:search(m)
