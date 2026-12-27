"""Independent support scan, then all 256 vertices and bit flips. Requires NumPy."""
from itertools import combinations, product

import numpy as np


def supports():
    # Split the 24 slots in two. For each support half, store how many
    # products fire at each of the 16 selector settings. Three active
    # products cannot be bounded. The separate sign test below handles four.
    pairs = list(combinations(range(4), 2))
    slots = [(i, j, a, b) for i, j in pairs for a, b in product(range(2), repeat=2)]
    fires = np.array([[s[i] == a and s[j] == b for s in product(range(2), repeat=4)]
                      for i, j, a, b in slots], dtype=np.int8)
    incidence = np.array([[k in (i, j) for k in range(4)]
                          for i, j, _, _ in slots], dtype=np.int64)
    half = ((np.arange(4096)[:, None] >> np.arange(12)) & 1).astype(np.int8)
    left = half @ fires[:12]
    right = half @ fires[12:]
    keep = np.array([True, True, True, False, True, False, False])
    # Compute legal edge sets independently using all 16 assignments
    # of the four free signs and all 2^6 choices of edge signs.
    sx = np.array(list(product([-1, 1], repeat=4)))
    mon = np.array([sx[:, i]*sx[:, j] for i, j in pairs])
    signs = np.array(list(product([-1, 1], repeat=6)))
    legal = np.array([np.any(np.abs((signs*row) @ mon).max(axis=1) <= 2)
                      for row in product([0, 1], repeat=6)])
    edgecodes = fires * np.repeat(1 << np.arange(5, -1, -1), 4)[:, None]
    result = []
    for start in range(0, 4096, 64):
        counts = left[start:start+64, None, :] + right
        i, j = np.nonzero(keep[counts].all(axis=2))
        rows = np.hstack((half[start+i], half[j]))
        n = rows.sum(axis=1)
        # Same safe incidence bound as the C++ scan.
        rows = rows[(n > 0) & (16 * (rows @ incidence).max(axis=1) <= n*n)]
        result.extend(rows[legal[rows @ edgecodes].all(axis=1)])
    return result


def check():
    # Generate channel values from physical signs, independent of selectors.
    x = 1 - 2 * ((np.arange(256) >> np.arange(8)[:, None]) & 1)
    channels = [((a+b)//2, (a-b)//2) for a, b in zip(x[::2], x[1::2])]
    products = np.array([a*b for left, right in combinations(channels, 2)
                         for a in left for b in right], dtype=np.int16)
    # Put one negative edge on the 0-1-2-3-0 cycle. With all channels
    # filled identically, each site transmits its first physical sign.
    cycle = np.repeat([1, 0, -1, 1, 0, 1], 4)
    assert np.all(np.abs(cycle @ products) == 2)
    assert np.max(np.abs(np.abs(cycle) @ products)) == 4
    groups = {}
    for row in supports():
        n = int(row.sum())
        groups.setdefault(n, []).append(np.flatnonzero(row))
    counted = {}
    print("N supports signs feasible score_two all_bits_ties")
    for n, group in sorted(groups.items()):
        good = ties = full = 0
        for idx in group:
            for start in range(0, 1 << n, 2048):
                masks = np.arange(start, min(start+2048, 1 << n))
                signs = 1 - 2*((masks[:, None] >> np.arange(n)) & 1)
                raw = signs.astype(np.int16) @ products[idx]
                valid = raw[np.abs(raw).max(axis=1) <= 2].astype(np.int64)
                if not len(valid):
                    continue
                good += len(valid)
                assert np.all(valid.sum(axis=1) == 0)
                v = (valid**2).sum(axis=1)
                assert np.all(v == 64*n)
                flips = np.array([((valid-valid[:, np.arange(256) ^ (1 << i)])**2).sum(axis=1)
                                  for i in range(8)])
                gap = 4*256*flips.max(axis=0) - 2*v*v
                assert np.all(gap >= 0)
                ties += int((gap == 0).sum())
                full += int(((gap == 0) & (flips.min(axis=0) > 0)).sum())
        counted[n] = (good, ties)
        print(n, len(group), len(group) << n, good, ties, full)
    assert counted == {8: (18432, 6336), 9: (1536, 0), 10: (3072, 0),
                       12: (1536, 0), 16: (384, 384)}


if __name__ == "__main__":
    check()
