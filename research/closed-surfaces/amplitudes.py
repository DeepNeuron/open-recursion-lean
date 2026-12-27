"""Release each oriented amplitude independently. Rounding and replay are exact."""
from pathlib import Path
import json
import numpy as np
from scipy.optimize import minimize
from surfaces import meshes, audit, radius, score


def run(name, count):
    n,arcs,_ = audit(meshes()[name])
    m = len(arcs)
    signs = 1 - 2*((np.arange(1 << (2*n-1))[:,None] >> np.arange(2*n)) & 1)
    p = (signs[:,::2]+signs[:,1::2])//2
    q = (signs[:,::2]-signs[:,1::2])//2
    cuts = np.array([p[:,i]*q[:,j] for i,j in arcs]).T
    cuts = np.unique(np.vstack((cuts,-cuts)),axis=0)
    incidence = np.array([[int(i in e) for e in arcs] for i in range(n)])
    box = np.column_stack((cuts,np.zeros(len(cuts))))
    def objective(z):
        v,t = z[:-1],z[-1]
        return -(v@v)/np.sqrt(t),np.r_[-2*v/np.sqrt(t),.5*(v@v)/t**1.5]
    def check(v):
        w = np.zeros((n,n),dtype=np.int64)
        c = np.rint(v/np.max(np.abs(v))*100000).astype(np.int64)
        for e,a in zip(arcs,c):
            w[e] = a
        r = radius(w)
        assert r == np.max(cuts@c)
        return score(w,r), c.tolist(), r
    rng = np.random.default_rng(519)
    samples = {}
    ref = json.loads(Path("witnesses.json").read_text())[name]["signed"]["weights"]
    # Last experiment forces a nonzero magnitude on every normalized arc.
    for mode in ("free","live"):
        best = None
        success = 0
        for k in range(count):
            v = rng.normal(size=m)
            if k == 0:
                v = np.array(ref,dtype=float)
            elif k == 1:
                v = np.array([1. if e in [(0,2),(2,3 if n==4 else 4),(3 if n==4 else 4,0)]
                              else 0. for e in arcs])
            if mode == "live":
                v = np.where(v<0,-1,1)*np.maximum(abs(v),.4)
            v /= np.max(cuts@v)
            z = np.r_[v,np.max(incidence@(v*v))]
            bounds = [(-1,1) if mode=="free" else ((.025,1) if a>0 else (-1,-.025))
                      for a in v]+[(1e-7,2)]
            cons = [dict(type="ineq",fun=lambda t:1-box@t,jac=lambda t:-box),
                    dict(type="ineq",fun=lambda t:t[-1]-incidence@(t[:-1]**2),
                         jac=lambda t:np.column_stack((-2*incidence*t[:-1],np.ones(n))))]
            res = minimize(objective,z,jac=True,method="SLSQP",constraints=cons,bounds=bounds,
                           options=dict(maxiter=120,ftol=1e-10))
            success += int(res.success)
            for vec in (v,res.x[:-1]):
                candidate = check(vec)
                if mode == "live" and not all(candidate[1]):
                    continue
                if best is None or candidate[0] < best[0]:
                    best = candidate
        rho,c,r = best
        print(name,mode,success,count,str(rho),float(rho),sum(a!=0 for a in c),flush=True)
        samples[mode] = dict(weights=c,radius=r,score=str(rho))
    return samples


if __name__ == "__main__":
    results = {"tetra":run("tetra",64),"octa":run("octa",16)}
    Path("continuous.json").write_text(json.dumps(results,indent=1)+"\n")
