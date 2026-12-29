"""Cyclic overlap and marked trace checks for WILSON-STEP (80) and (83).

Only the algebra on a finite field and exact rational path probabilities are
tested. No Monte Carlo sampling of the lattice measure is involved.
"""
from collections import Counter
from itertools import product
from fractions import Fraction as F
from unittest import TestCase
import unittest


def fans(r, a, c):
    """All reversible cell paths of (80) with equal weights."""
    qstar = 1 << ((r // 8).bit_length() - 1)
    scales = [2**j for j in range(1, qstar.bit_length())]
    choices = [range(q, 2*q, 2) for q in scales]

    def arc(a, u, columns, left):
        x, y = 0, a
        edges = []
        for q, col in zip(scales + [r], (*columns, r//2)):
            assert x <= col
            edges.extend(('x', i if left else r-i-1, y) for i in range(x, col))
            if col == r//2:
                assert y == u
                return edges
            x = col
            h = a + 2 * int(F(q*(u-a), 2*qstar))
            edges.extend(('y', x if left else r-x, j)
                         for j in range(min(h, y), max(h, y)))
            y = h

    for u in range(0, r+1, 2):
        for left, right in product(product(*choices), repeat=2):
            yield arc(a, u, left, True) + arc(c, u, right, False)[::-1]


def overlap_kernel(r):
    heights = list(range(0, r+1, 2))
    n = len(heights)
    uses = {}
    count = None
    for i, a in enumerate(heights):
        for j, c in enumerate(heights):
            paths = list(fans(r, a, c))
            if count is None:
                count = len(paths)
            assert len(paths) == count
            for path in paths:
                assert len(set(path)) == len(path) <= 3*r
                for link in path:
                    uses.setdefault(link, Counter())[i, j] += 1
    kernel = [[0]*(n*n) for _ in range(n*n)]
    for counts in uses.values():
        for (i, j), x in counts.items():
            for (s, t), y in counts.items():
                kernel[i*n+s][j*n+t] += x*y
    assert kernel == list(map(list, zip(*kernel)))
    # Normalization includes the probability of one pair of offsets.
    return kernel, (n*count)**2


# Signed integer encoding of the unit quaternion group, 1, i, j, k.
TABLE = ((1, 2, 3, 4), (2, -1, 4, -3),
         (3, -4, -1, 2), (4, 3, -2, -1))


def mult(x, y):
    return (1 if x*y > 0 else -1) * TABLE[abs(x)-1][abs(y)-1]


def conj(x):
    return x if abs(x) == 1 else -x


def scalar(x):
    return x if abs(x) == 1 else 0


def transport(path, field, marks):
    x = 1
    for e, sign in path:
        v = marks.get(e, field[e])
        x = mult(x, v if sign > 0 else conj(v))
    return x


def tiny(i, a, b):
    """One two-column cell with an optional vertical link at the midpoint."""
    p = [(('x', 2*i, a), 1)]
    if a != b:
        p.append((('y', 2*i+1, 0), b-a))
    p.append((('x', 2*i+1, b), 1))
    return p


def terms(p, q, x, y):
    """Direct enumeration of partial derivatives of two ordered products."""
    links = sorted(set(dict(p)) & set(dict(q)))
    for z in product(range(5), repeat=len(links)):
        marks = {e: v for e, v in zip(links, z) if v}
        yield len(marks), transport(p, x, marks), transport(q, y, marks)


def fields(seed):
    from random import Random
    random = Random(seed)
    links = sorted({e for i, a, b in product(range(2), repeat=3)
                    for e, _ in tiny(i, a, b)})
    return [{e: random.randint(1, 4) for e in links} for _ in range(2)]


def pair_blocks(i, x, y):
    """Two colors realized by the real representation z -> u z v*."""
    result = {}
    for a, b, c, d in product(range(2), repeat=4):
        for j, u, v in terms(tiny(i, a, c), tiny(i, b, d), x, y):
            for col in range(1, 5):
                row = mult(mult(u, col), conj(v))
                result.setdefault(j, Counter())[
                    (a, b, abs(row)), (c, d, col)] += 1 if row > 0 else -1
    return result


def closure(x, y):
    first, last = [pair_blocks(i, x, y) for i in range(2)]
    coeff = Counter()
    for j, p in first.items():
        for k, q in last.items():
            coeff[j+k] += sum(value*q[b, a] for (a, b), value in p.items())
    return coeff


def direct(x, y):
    coeff = Counter()
    for a, b, c, d in product(range(2), repeat=4):
        p = tiny(0, a, c) + tiny(1, c, a)
        q = tiny(0, b, d) + tiny(1, d, b)
        for j, u, v in terms(p, q, x, y):
            coeff[j] += 4*scalar(u)*scalar(v)
    return coeff


class CyclicTests(TestCase):
    def test_hilbert_schmidt(self):
        for r in (16, 32):
            kernel, scale = overlap_kernel(r)
            hs = F(sum(t*t for row in kernel for t in row), scale**2)
            self.assertLess(hs, 300)
            self.assertGreater(hs, 0)

    def test_marked_products(self):
        signal = False
        for seed in [2, 7, 18]:
            x, y = fields(seed)
            a, b = closure(x, y), direct(x, y)
            self.assertEqual(dict(a), dict(b))
            signal |= any(v for j, v in a.items() if j >= 2)
        self.assertTrue(signal)


if __name__ == "__main__":
    unittest.main()
