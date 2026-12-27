"""Independent integer tests on physical signs. No Lean tables or face masks."""
from fractions import Fraction
from itertools import product

import numpy as np


def audit(name, rim):
    n = 2*(1 + max(max(e) for e in rim))
    x = 1 - 2*((np.arange(1 << n) >> np.arange(n)[:, None]) & 1)
    channel = np.stack(((x[::2]+x[1::2])//2, (x[::2]-x[1::2])//2))
    signs = np.array(list(product([-1, 1], repeat=9)), dtype=np.int16)
    # Every independent edge sign and a genuine three-copy blend.
    weights = np.repeat([2, 3, 5], 3)
    used = set()
    choices = []
    for i, j in rim:
        for v in (0, i, j):
            choices.append((0, 1) if v in used else (0,))
            used.add(v)
    best = None
    count = 0
    negative_only = 0
    for relative in product(*choices):
        terms = []
        for (i, j), (h, u, v) in zip(rim, np.reshape(relative, (3, 3))):
            terms.extend((channel[u, i]*channel[v, j],
                          channel[h, 0]*channel[1-u, i],
                          channel[1-h, 0]*channel[1-v, j]))
        terms = np.asarray(terms, dtype=np.int16)
        all_three = signs @ terms
        assert np.all(np.max(np.abs(all_three), axis=1) == 3)
        negative_only += int(np.sum(np.max(all_three, axis=1) < 3))
        raw = ((signs * weights) @ terms).astype(np.int16)
        assert np.all(np.abs(raw).max(axis=1) == 10)
        assert np.all(raw.sum(axis=1) == 0)
        energy = (raw*raw).sum(axis=1)
        flips = []
        for i in range(n):
            delta = raw - raw[:, np.arange(1 << n) ^ (1 << i)]
            flips.append((delta*delta).sum(axis=1))
        peak = np.max(flips, axis=0)
        numer = 100*(1 << n)*peak
        denom = energy*energy
        assert np.all(9*numer > 16*denom)
        scores = (Fraction(int(a), int(b)) for a, b in zip(numer, denom))
        current = min(scores)
        best = current if best is None else min(best, current)
        count += len(signs)
    print(name, count, negative_only, best)


if __name__ == "__main__":
    print("layout signed_patterns negative_only minimum_2_3_5")
    audit("book", [(1, 2), (1, 3), (1, 4)])
    audit("fan", [(1, 2), (2, 3), (3, 4)])
    audit("tet", [(1, 2), (2, 3), (3, 1)])
