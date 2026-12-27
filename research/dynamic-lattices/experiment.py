"""Four coupled octahedra. Generate candidates, then score integer snapshots."""
from fractions import Fraction
from itertools import product, combinations
import json
import numpy as np
from scipy.optimize import minimize

EDGES = [(j,k) for j,k in combinations(range(6),2) if j//2 != k//2]
SIGNS = (1,-1)
N = 4


def model(right, twist):
    # Physical edge map. Bits 0..3 are shared, 4..19 private.
    edges = []
    for i in range(N):
        private = iter(range(4+4*i,8+4*i))
        bits = [i if j==0 else (i+1)%N if j==right else next(private) for j in range(6)]
        edges.extend((bits[j],bits[k]) for j,k in EDGES)
    assert len(set(tuple(sorted(e)) for e in edges))==48
    incidence = np.array([[i in e for e in edges] for i in range(20)],dtype=int)
    # Last cell sees the far terminal through the signed seam.
    seam = np.ones((4,12),dtype=int)
    seam[-1] = [twist if right in e else 1 for e in EDGES]
    # Local field tables grouped by (terminal parity, common output sign).
    rows = []
    for parity,sense in product(SIGNS,repeat=2):
        for private in product(SIGNS,repeat=4):
            v = iter(private)
            x = [1 if j==0 else parity if j==right else next(v) for j in range(6)]
            rows.append([sense*x[j]*x[k] for j,k in EDGES])
    allowed = []
    for parity in product(SIGNS,repeat=4):
        if np.prod(parity)==twist:
            for s in range(2):
                row = np.zeros((4,4),dtype=int)
                for i,t in enumerate(parity):
                    row[i,1-t+s] = 1
                allowed.append(row.ravel())
    return np.array(rows),np.array(allowed),incidence,seam


def evaluate(w, data):
    rows,allowed,incidence,_ = data
    profile = (w @ rows.T).reshape(16,16).max(1)
    radius = (allowed @ profile).max()
    peak = (incidence @ (w.ravel()**2)).max()
    energy = (w**2).sum()
    return radius,peak,energy,profile


def record(w,data,source):
    c = np.rint(w * (10000/np.max(abs(w)))).astype(np.int64)
    R,D,S,_ = evaluate(c,data)
    score = Fraction(4*int(D)*int(R)**2,int(S)**2)
    return dict(source=source,score=str(score),R=int(R),D=int(D),S=int(S),
                weights=(c*data[3]).tolist())


def motions():
    dt = 0.08
    for k,drag in [(0,0),(2,0),(2,0.18),(2,1.2)]:
        shift = np.roll(np.eye(N),1,axis=0)
        K = np.eye(N)+k*(2*np.eye(N)-shift-shift.T)
        q = np.array([0.05,-0.18,0.11,0.26])
        v = np.zeros(N)
        def energy(q,v):
            return (v@v+q@K@q)/2
        for step in range(1,257):
            force = 0.65*np.cos(2.4*dt*(step-.5)+np.arange(N)*1.7)
            m = np.linalg.solve((1+dt*drag/2)*np.eye(N)+dt**2*K/4, v+dt*(force-K@q)/2)
            u,z = q+dt*m,2*m-v
            assert abs(energy(u,z)-energy(q,v)-dt*(m@force-drag*(m@m))) < 1e-11
            q,v = u,z
            yield f"k={k},drag={drag}",step,q


def anisotropy(q,right):
    corners = np.array([s*e for e in np.eye(3) for s in SIGNS])
    axis = corners[right]-corners[0]
    a,b,c = axis/np.linalg.norm(axis)
    J = np.array([[0,-c,b],[c,0,-a],[-b,a,0]])
    weights = []
    for angle in q:
        Q = np.eye(3)+np.sin(angle)*J+(1-np.cos(angle))*(J@J)
        d = corners@Q.T - [0.1,-0.21,0.13]
        gain = 1/((d*d)@[1,2,5])
        # Oriented triangle in the three opposite pairs.
        def sign(j,k):
            return (-1)**(k%2 if k//2==j//2+1 else j%2)
        weights.append([sign(j,k)*gain[j]*gain[k] for j,k in EDGES])
    return np.array(weights)


def attack(data,seed):
    # Free all 48 coefficients. Auxiliary variables are 16 conditional
    # maxima and a common upper bound on the 20 squared loads.
    rows,allowed,incidence,_ = data
    A = np.zeros((272,65))
    A[:256,:48] = -np.kron(np.eye(4),rows)
    A[:256,48:64] = np.repeat(np.eye(16),16,axis=0)
    A[256:,48:64] = -allowed
    rhs = np.r_[np.zeros(256),np.ones(16)]

    def target(y):
        c,t = y[:48],y[-1]
        return -(c@c)/np.sqrt(t),np.r_[-2*c/np.sqrt(t),np.zeros(16),0.5*(c@c)/t**1.5]

    def loads(y):
        return y[-1]-incidence@(y[:48]**2)

    def jac(y):
        return np.column_stack((-2*incidence*y[:48],np.zeros((20,16)),np.ones(20)))

    constraints = [dict(type='ineq',fun=lambda y: A@y+rhs,jac=lambda y:A),
                   dict(type='ineq',fun=loads,jac=jac)]
    rng = np.random.default_rng(seed)
    for trial in range(24):
        w = rng.normal(size=(4,12))
        R,D,_,profile = evaluate(w,data)
        y = np.r_[w.ravel()/R,profile/R,D/R**2]
        res = minimize(target,y,jac=True,method="SLSQP",constraints=constraints,
                       bounds=[(None,None)]*64+[(1e-5,2)],options={'ftol':1e-10,'maxiter':150})
        # Recompute even failed iterates independently of the epigraph.
        w = res.x[:48].reshape(4,12)
        if np.isfinite(w).all() and abs(w).max()>1e-8:
            yield record(w,data,f"free trial {trial}, converged={res.success}")


def run(right,twist):
    data = model(right,twist)
    out = {}
    def consider(label,item):
        if label not in out or Fraction(item['score'])<Fraction(out[label]['score']):
            out[label] = item
    consider("fixed",record(anisotropy(np.zeros(4),right),data,"zero angles"))
    for label,step,q in motions():
        consider(label,record(anisotropy(q,right),data,f"step {step}"))
    for item in attack(data,6000+10*right+twist):
        consider("free",item)
    if right==1:
        path = np.tile([int(e in [(0,2),(1,2)]) for e in EDGES],(4,1))
        consider("path",record(path,data,"two-edge paths"))
        flat = np.zeros((4,12))
        flat[0] = [(-1)**(k%2 if k//2==j//2+1 else j%2) for j,k in EDGES]
        consider("isolated",record(flat,data,"flat triangle on three pairs"))
    return out


if __name__=="__main__":
    results = []
    for right,twist in product([1,2],SIGNS):
        out = run(right,twist)
        for label,item in out.items():
            print(right,twist,label,round(float(Fraction(item['score'])),7),item['source'],flush=True)
            results.append(dict(right=right,twist=twist,label=label,**item))
    with open("snapshots.jsonl","w") as f:
        for item in results:
            f.write(json.dumps(item)+"\n")
