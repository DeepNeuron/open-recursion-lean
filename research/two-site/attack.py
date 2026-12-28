"""Independent attack through direct cube values and a pointwise LP.

The integer score sweep is exact and the root check is one-sided. The
continuous search is diagnostic only. Neither uses the orbit data.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt
import numpy as np
from scipy.optimize import linprog

def exact():
    # Two branches, three private sites each, plus a free terminal edge.
    # Opposite signs on the shared pair select different conditional envelopes.
    signs = list(product((-1,1),repeat=3))
    edges = list(combinations(range(5),2))[1:]
    def summarize(w):
        vals=[]
        for b in (-1,1):
            vals.append([sum(c*t[i]*t[j] for c,(i,j) in zip(w,edges))
                         for t in [(1,b)+s for s in signs]])
        loads=[sum(c*c for (i,j),c in zip(edges,w) if k in (i,j)) for k in range(5)]
        return (tuple((min(v),max(v)) for v in vals),tuple(loads[:2]),tuple(sorted(loads[2:])))
    # Quotient identical envelopes and loads before the Cartesian product.
    profiles=sorted({summarize(w) for w in product((-1,0,1),repeat=len(edges))})
    denom=10**9
    def root(n):return isqrt(n*denom**2)
    count=strict=0
    best=Q(1000)
    for k,(u,a,c) in enumerate(profiles):
        for v,b,d in profiles[:k+1]:
            loss=sum(max(y-x for x,y in z) for z in (u,v))
            for e in range(-2,3):
                lo=min(u[0][0]+v[0][0]-e,u[1][0]+v[1][0]+e)
                hi=max(u[0][1]+v[0][1]-e,u[1][1]+v[1][1]+e)
                w=hi-lo
                if not w:continue
                loads=(a[0]+b[0]+e*e,a[1]+b[1]+e*e)+c+d
                energy=sum(loads)//2
                peak=max(loads)
                # rho = peak * width^2 / energy^2 after optimal centering.
                assert 9*peak*w*w >= 16*energy*energy
                if loss>w:
                    strict+=1
                    assert 9*peak*w*w > 16*energy*energy
                # Lower rounding detects a violation above integer precision.
                assert 2*sum(map(root,loads)) + (3*denom-2*(root(2)+1))*max(0,loss-w) <= 3*w*denom
                if peak*w*w*best.denominator < best.numerator*energy*energy:
                    best=Q(peak*w*w,energy*energy)
                count+=1
    print('Exact sweep: profiles',len(profiles),'tests',count,'positive excess',strict,'min score',best,flush=True)

def search(pages,steps=36):
    # One shared edge, one constant, 14 independent edges per page.
    # Variables for the two sector upper/lower envelopes eliminate the
    # exponential global cube. Scoring recomputes all extrema independently.
    n=2+4*pages
    local=list(combinations(range(6),2))[1:]
    all_edges=[(0,1)]
    for i in range(pages):
        labels=[0,1]+list(range(2+4*i,6+4*i))
        all_edges.extend((labels[a],labels[b]) for a,b in local)
    N=len(all_edges)
    H=np.array([[int(i in e) for e in all_edges] for i in range(n)])
    g=[];rhs=[];panels=[]
    for k,b in enumerate((-1,1)):
        Y=np.array([(1,b)+s for s in product((-1,1),repeat=4)])
        panel=np.stack([Y[:,i]*Y[:,j] for i,j in local],1)
        panels.append(panel)
        for r,s in enumerate((-1,1)):
            idx=N+1+(2*k+r)*pages
            z=np.zeros(N+1+4*pages)
            z[0]=s*b;z[N]=s;z[idx:idx+pages]=1
            g.append(z);rhs.append(1)
            for i in range(pages):
                w=np.zeros((16,len(z)))
                w[:,1+14*i:15+14*i]=s*panel
                w[:,idx+i]=-1
                g.extend(w);rhs.extend([0]*16)
    g=np.array(g)
    rng=np.random.default_rng(1907+pages)
    best=0;low=1e10;worst=-1e10;tested=0
    for _ in range(steps):
        c=rng.normal(size=N)
        for step in range(6):
            opt=linprog(-np.pad(c,(0,g.shape[1]-N)),A_ub=g,b_ub=rhs,bounds=(None,None))
            assert opt.success
            w=opt.x[:N]
            y=np.stack([w[1:].reshape(pages,14)@p.T for p in panels])
            lo=y.min(2).sum(1)+np.array([-w[0],w[0]])
            hi=y.max(2).sum(1)+np.array([-w[0],w[0]])
            radius=(max(hi)-min(lo))/2
            assert 0<radius<=1+1e-7
            excess=max(0,np.ptp(y,axis=2).max(axis=0).sum()/(2*radius)-1)
            load=H@(w*w)
            L=np.sqrt(load).sum()/radius
            score=4*load.max()*radius**2/(w@w)**2
            worst=max(worst,L+(3-2*np.sqrt(2))*excess-3)
            best=max(best,L);low=min(low,score);tested+=1
            c=w*(H.T@(1/np.sqrt(np.maximum(load,1e-12))))
    assert worst<1e-7 and low>16/9-1e-7
    print(f'LP pages={pages} sites={n} solves={tested} max_L={best:.9f} min_score={low:.9f} max_violation={max(worst,0):.9f}',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    exact()
    for pages in [2,3,6,12,24]:search(pages)
