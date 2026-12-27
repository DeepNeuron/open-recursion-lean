"""Joint amplitude steps from the signed 12-site surfaces, with a cut oracle."""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from surfaces import audit, meshes, patterns, radius, score


def separating(w, arcs):
    """Return potentially active directed cuts with signs maximizing each column."""
    rows = []
    for mat,reverse,k in [(w,False,6),(w.T,True,5)]:
        x,mask = patterns(12,k)
        z = (x@mat)*mask
        value = np.abs(z).sum(1)
        ix = np.argsort(-value,kind="stable")[:96]
        left = x[ix]
        right = (2*(z[ix]>=0)-1)*mask[ix]
        if reverse:
            left,right = right,left
        rows.extend(np.array([left[:,i]*right[:,j] for i,j in arcs]).T)
    return np.unique(np.array(rows),axis=0)


def tune(name,faces):
    _,arcs,_ = audit(faces)
    m = len(arcs)
    key = json.loads(Path("witnesses.json").read_text())[name]["signed"]
    sign = np.array(key["weights"])
    assert np.all(abs(sign)==1)
    def matrix(a):
        w = np.zeros((12,12),dtype=a.dtype)
        for e,v in zip(arcs,sign*a):
            w[e] = v
        return w
    deg = np.array([[int(i in e) for e in arcs] for i in range(12)])
    best = score(matrix(np.ones(m,dtype=int)))
    c = sign.copy()
    constraints = set()
    steps = 0
    for delta in [.15,.35]:
        a = np.ones(m)
        for _ in range(40):
            steps += 1
            constraints.update(map(tuple,separating(matrix(a),arcs)*sign))
            cuts = np.array(sorted(constraints))
            A = np.vstack([np.column_stack([deg,np.zeros(12)]),
                           np.column_stack([cuts,-np.ones(len(cuts))])])
            b = np.r_[np.full(12,deg.sum(1).max()),np.zeros(len(cuts))]
            res = linprog(np.r_[np.zeros(m),1],A_ub=A,b_ub=b,
                          A_eq=[np.r_[np.ones(m),0]],b_eq=[m],
                          bounds=[(1-delta,1+delta)]*m+[(0,None)],method="highs")
            assert res.success
            a = res.x[:-1]
            # Try shorter steps too. All scores are computed after rounding.
            for t in [1,.5,.25]:
                z = np.rint(200*(1+t*(a-1))).astype(np.int64)
                s = score(matrix(z))
                if s < best:
                    best,c = s,z*sign
            if max(separating(matrix(a),arcs)@(sign*a)) <= res.x[-1]+1e-7:
                break
    r = radius(matrix(abs(c)))
    print(name,steps,r,best,float(best),flush=True)
    return dict(joint=dict(weights=c.tolist(),radius=r,score=str(best)))


if __name__ == "__main__":
    results = {k:tune(k,f) for k,f in meshes().items() if k in ("icosa","torus","flipped")}
    Path("joint.json").write_text(json.dumps(results,indent=1)+"\n")
