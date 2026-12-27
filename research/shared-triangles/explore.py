"""Continuous search on every physical cross-edge, followed by integer replay."""
from itertools import combinations
from fractions import Fraction

import numpy as np
from scipy.optimize import minimize
from scipy.spatial import Delaunay

POINTS = {
    "fan": [(-1, 4), (0, 0), (4, 0), (6, 3), (3, 7)],
    "tet": [(2, 1), (0, 0), (6, 0), (2, 5)],
}
FACES = {"book": [(0, 1, k) for k in (2, 3, 4)],
         "fan": [(0, 1, 2), (0, 2, 3), (0, 3, 4)],
         "tet": [(0, 1, 2), (0, 2, 3), (0, 1, 3)]}


def search(name):
    faces = FACES[name]
    if name in POINTS:
        mesh = Delaunay(POINTS[name])
        assert sorted(tuple(sorted(map(int, t))) for t in mesh.simplices) == sorted(faces)
    sites = sorted(set(e for f in faces for e in combinations(f, 2)))
    edges = [(2*i+a, 2*j+b) for i, j in sites for a in range(2) for b in range(2)]
    n = 2*(max(max(f) for f in faces)+1)
    x = 1-2*((np.arange(1 << n)[:, None] >> np.arange(n)) & 1)
    signs = np.array([x[:, i]*x[:, j] for i, j in edges]).T
    incidence = np.array([[int(k in e) for e in edges] for k in range(n)])
    h = len(x)//2
    box = np.vstack((signs[:h], -signs[:h])).astype(float)
    # A normalization by the exact radius makes every nonzero integer
    # vector admissible even when the floating optimizer stops early.
    def replay(v):
        c = np.rint(100000*v/np.abs(v).max()).astype(np.int64)
        raw = signs @ c
        radius = int(np.abs(raw).max())
        energy = int(c @ c)
        peak = int((incidence @ (c*c)).max())
        assert raw.sum() == 0 and int(raw @ raw) == energy * len(raw)
        flips = [raw-raw[np.arange(len(raw)) ^ (1 << k)] for k in range(n)]
        assert max(int(d @ d) for d in flips) == 4*peak*len(raw)
        score = Fraction(4*radius*radius*peak, energy*energy)
        if score < Fraction(16, 9):
            raise AssertionError((name, score, c.tolist()))
        return score

    # Maximize variance / sqrt(peak) with an epigraph for peak.
    def target(z):
        c, t = z[:-1], z[-1]
        return -(c @ c)/np.sqrt(t), np.r_[-2*c/np.sqrt(t), (c @ c)/(2*t**1.5)]

    mat = np.column_stack((box, np.zeros(len(box))))
    cons = [dict(type="ineq", fun=lambda z: 1-mat @ z, jac=lambda z: -mat),
            dict(type="ineq", fun=lambda z: z[-1]-incidence @ (z[:-1]**2),
                 jac=lambda z: np.column_stack((-2*incidence*z[:-1], np.ones(n))))]
    rng = np.random.default_rng(263)
    for family in ("triangle", "random", "singlet"):
        best = None
        converged = 0
        for _ in range(1 if family == "triangle" else 24):
            if family == "triangle":
                v = np.array([(-1.)**(j%2 if (i//2, j//2) != (0, 2) else i%2)
                              if j < 6 else 0. for i, j in edges])
            elif family == "random":
                v = rng.normal(size=len(edges))
            else:
                # Planar singlet correlator, one angle per physical bit.
                angle = rng.uniform(0, 2*np.pi, n)
                v = np.array([-np.cos(angle[i]-angle[j]) for i, j in edges])
            v /= np.abs(box @ v).max()
            z = np.r_[v, (incidence @ (v*v)).max()]
            res = minimize(target, z, jac=True, method="SLSQP", constraints=cons,
                           bounds=[(None, None)]*len(v)+[(1e-8, 1)],
                           options={"maxiter": 120, "ftol": 1e-10})
            converged += int(res.success)
            for c in (v, res.x[:-1]):
                score = replay(c)
                if best is None or score < best:
                    best = score
        print(name, family, converged, best, float(best), flush=True)


if __name__ == "__main__":
    for shape in FACES:
        search(shape)
