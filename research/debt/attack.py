"""Independent ring tests. No Lean data or prior search code is loaded."""
from fractions import Fraction
from itertools import product
import numpy as np
from scipy.optimize import linprog

PAIRS = np.array(list(product([-1, 1], repeat=2)), dtype=np.int64)


def grid(n):
    """Enumerate every sign on all 4n edges and every assignment up to reversal."""
    sites = np.arange(2*n).reshape(n, 2)
    edges = [(a, b) for i in range(n)
             for a in sites[i] for b in sites[(i+1) % n]]
    x = np.array(list(product([-1, 1], repeat=2*n-1)), dtype=np.int16)
    x = np.column_stack([np.ones(len(x), dtype=np.int16), x])
    A = np.array([x[:, i]*x[:, j] for i, j in edges])
    hits = 0
    bins = {}
    for i in range(0, 2**(4*n), 4096):
        codes = np.arange(i, min(i+4096, 2**(4*n)))
        w = (1 - 2*((codes[:, None] >> np.arange(4*n)) & 1)).astype(np.int16)
        widths = np.ptp(w@A, axis=1)
        for k, count in zip(*np.unique(widths, return_counts=True)):
            score = Fraction(4*int(k)**2, (4*n)**2)
            bins[score] = bins.get(score, 0) + int(count)
            hits += int(score < 2)*int(count)
    assert sum(bins.values()) == 2**(4*n)
    assert (n == 3 and min(bins) == Fraction(16, 9) and hits == 64) or (n > 3 and hits == 0)
    print('grid', n, 'cases', sum(bins.values()), 'minimum', min(bins),
          'minimizers', bins[min(bins)], 'below_two', hits, flush=True)


# Edge order per page: cross, within outgoing pair, eight spokes, private.
EDGES = list(product((0, 1), (2, 3))) + [(2, 3)] + list(product(range(4), (4, 5))) + [(4, 5)]
LOCAL = np.array([[*a, *b, *c] for a, b, c in product(PAIRS, repeat=3)])
DESIGN = np.array([LOCAL[:, i]*LOCAL[:, j] for i, j in EDGES]).T


def geometry(n):
    bonds = []
    for k in range(n):
        ids = [2*k, 2*k+1, (2*k+2) % (2*n), (2*k+3) % (2*n), 2*n+2*k, 2*n+2*k+1]
        bonds += [tuple(sorted((ids[i], ids[j]))) for i, j in EDGES]
    assert len(set(bonds)) == 14*n
    return bonds, np.array([[int(i in e) for e in bonds] for i in range(4*n)])


def oracle(w, direction):
    """Return a maximizing sign row via backtracking. State includes the starting pair."""
    f = (DESIGN @ w.reshape(-1, 14).T).T.reshape(-1, 4, 4, 4)*direction
    val = np.where(np.eye(4), 0., -np.inf)
    prev = []
    for tile in f:
        cost = val[:, :, None] + tile.max(2)[None, :, :]
        prev.append(cost.argmax(1))
        val = cost.max(1)
    start = int(val.diagonal().argmax())
    b = start
    rows = []
    for tile, back in zip(f[::-1], prev[::-1]):
        a = back[start, b]
        rows.append(DESIGN[16*a + 4*b + tile[a, b].argmax()])
        b = a
    row = np.concatenate(rows[::-1])
    assert b == start and abs(direction*(w@row) - val[start, start]) < 1e-7
    return row


def width_cut(w):
    return oracle(w, 1) - oracle(w, -1)


def full_check(n, rng):
    bonds, _ = geometry(n)
    x = 1-2*((np.arange(1 << (4*n-1))[:, None] >> np.arange(4*n)) & 1)
    design = np.array([x[:, i]*x[:, j] for i, j in bonds]).T
    for _ in range(8):
        w = rng.integers(-4, 5, 14*n)
        assert w@width_cut(w) == np.ptp(design@w)


def check_debt(w, half, H):
    n = len(w)//14
    M = (H@(w*w)).max()
    blocks = w.reshape(n, 14)
    private = (blocks[:, 5:] @ DESIGN[:, 5:].T).reshape(n, 16, 4)
    # Interactions touching private signs can pay a guaranteed amount on each side.
    G = (private.max(2).min(1) - private.min(2).max(1)).sum()/2
    X = (blocks[:, :4]**2).sum()
    assert G >= abs(blocks[:, -1]).sum()-1e-7
    if n >= 4:
        assert X <= np.sqrt(2*M)*(half-G)+1e-7
    return 4*M*half**2/(w@w)**2


def hunt(n, rng):
    """Search the full closed polytope by dynamically separating violated widths."""
    _, H = geometry(n)
    # Every coefficient lies in [-1,1] by averaging its monomial against a centered f.
    rows = []
    best = np.inf
    for attempt in range(6):
        direction = rng.normal(size=14*n)
        if attempt % 2:
            direction.reshape(n, 14)[:, 5:] *= .45
        for _ in range(4):
            for _ in range(2500):
                opt = linprog(-direction, A_ub=np.array(rows) if rows else None,
                              b_ub=np.full(len(rows), 2.) if rows else None,
                              bounds=(-1., 1.))
                assert opt.success
                w = opt.x
                edge = width_cut(w)
                if edge@w <= 2+1e-7:
                    break
                rows.append(edge)
            else:
                raise AssertionError('cut limit')
            half = (edge@w)/2
            assert abs(half-1) < 1e-6
            best = min(best, check_debt(w, half, H))
            # Derivative of V/sqrt(M) with a mean subgradient at tied loads.
            loads = H@(w*w)
            active = H[loads >= loads.max()-1e-8].mean(0)
            direction = 2*w - w*(w@w)*active/loads.max()
            direction += rng.normal(size=len(w))*0.025
    print('full', n, 'objectives', 24, 'cuts', len(rows), 'minimum', round(best, 9), flush=True)
    assert best >= 16/9-1e-7


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = np.random.default_rng(14028)
    for n in (3, 4):
        full_check(n, rng)
    print('16 full-cube oracle comparisons passed', flush=True)
    for n in (3, 4, 5):
        grid(n)
    for n in (4, 5, 6, 7, 9, 15, 31, 99, 279):
        _, H = geometry(n)
        for i in range(64):
            w = rng.integers(-8, 9, 14*n)
            if i % 2:
                w.reshape(n, 14)[:, 4:] = 0
            check_debt(w, (w@width_cut(w))/2, H)
    print('576 integer debt tests passed', flush=True)
    for n in (3, 4, 5, 6):
        hunt(n, np.random.default_rng(400+n))
