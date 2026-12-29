"""Explicit controls and independent replay of the local integer test."""
from pathlib import Path
from math import isqrt
from itertools import combinations
from fractions import Fraction
import numpy as np
from attack import geometry, width_cut, check_debt

ROOT = Path(__file__).resolve().parents[1]


def reserve(row, r):
    nums = list(map(int, row.split()))
    den = nums.pop()
    if len(nums) == 17:
        nums.append(0)
    assert len(nums) == 18 and r % den == 0
    w = [a*(r//den) for a in nums]
    if w[16] == w[17] == 0:
        return 'flat'
    costs = []
    for i in range(6):
        u = sum(w[j]**2 for j, edge in enumerate(combinations(range(6), 2)) if i in edge)
        d = w[(0, 9, 14)[i//2]]
        t = abs(w[16+i//2]) if i < 4 else 0
        m = max(1, isqrt(u) - 3*t//2)
        num = u*(m+t) + d*d*t
        divisor = (m+t)*(m+2*t)
        fee = m + t + (num+divisor-1)//divisor
        costs.append((u, d, t, fee))
    total = sum(x[3] for x in costs)
    if 35*total <= 204*r:
        return 'regular'
    assert 25*total <= 147*r
    for u, d, t, fee in costs[:4]:
        assert 2*t == r and 4*u == 3*r*r and 4*d*d == r*r and 1000*fee >= 1469*r
    return 'exception'


def examples():
    # Local coordinates follow attack.EDGES, independently of Lean's lexicographic order.
    for n in (4, 5, 6, 279, 280):
        _, H = geometry(n)
        w = np.zeros(14*n, dtype=np.int64)
        w[:4] = [2, 2, 2, -2]
        assert w@width_cut(w) == 8
        assert check_debt(w, 4, H) == 2
        w[:14] = [1, -1, 1, -1, 0, 1, 1, -1, -1, 1, -1, 1, -1, 0]
        assert w@width_cut(w) == 8
        score = Fraction(int((H@(w*w)).max())*64, int(w@w)**2)
        assert score == Fraction(16, 9)
        assert abs(check_debt(w, 4, H)-float(score)) < 1e-12
    print('padded controls n=4,5,6,279,280: cross 2, private 16/9')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for source, r in [('moving/center.txt', 80313433200), ('two-site/seeds.txt', 232792560)]:
        rows = (ROOT/source).read_text().splitlines()
        tags = [reserve(row, r) for row in rows]
        print(source, {tag: tags.count(tag) for tag in sorted(set(tags))},
              'exception indices', [i for i, tag in enumerate(tags) if tag == 'exception'])
    examples()
