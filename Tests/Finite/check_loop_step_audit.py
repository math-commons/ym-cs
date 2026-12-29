"""Finite checks for the color averaging and the free scalar in WILSON-AUDIT.md.

The square has side N/8.  The finite sum below is divided by z.  No signed
integration estimate or assertion of uniformity follows from these tests.
"""
from itertools import permutations, product
from math import asinh, expm1, fsum, hypot, log, pi, prod, sin, sinh
from unittest import TestCase, main


def rotations():
    for perm in permutations(range(3)):
        parity = prod(1 if perm[i] < perm[j] else -1
                      for i in range(3) for j in range(i + 1, 3))
        for signs in product((-1, 1), repeat=3):
            if parity * prod(signs) == 1:
                yield perm, signs


def average(matrix, group):
    return [[sum(s[i] * s[j] * matrix[p[i]][p[j]] for p, s in group) / len(group)
             for j in range(3)] for i in range(3)]


def potential(t, steps=32768):
    """Midpoint integral for the planar potential D(t)."""
    omega = (2 * asinh(sin(pi * (i + 0.5) / (2 * steps))) for i in range(steps))
    return fsum(-expm1(-t * w) / sinh(w) for w in omega) / (2 * steps)


def scalar_difference(n, t):
    """Periodic square energy difference divided by z, using both orientations."""
    length = n // 8
    def weight(i, j):
        segment = (length if i == 0 else sin(pi * i * length / n) / sin(pi * i / n))
        return 4 * (sin(pi * j * length / n) * segment) ** 2

    def mode(i, j):
        w = 2 * asinh(hypot(sin(pi * i / n), sin(pi * j / n)))
        numerator = expm1(-t * w) * expm1(-(n - t) * w)
        return (weight(i, j) + weight(j, i)) * numerator / (2 * sinh(w) * -expm1(-n*w))

    return fsum(mode(i, j) for i in range(n) for j in range(n) if i + j) / n**3


class ContactAudit(TestCase):
    def test_color_projection(self):
        matrix = [[2, 1, -1], [1, 3, 2], [-1, 2, 7]]
        group = list(rotations())
        signs = [(p, s) for p, s in group if p == (0, 1, 2)]
        self.assertEqual((len(signs), len(set(group))), (4, 24))
        self.assertEqual(average(matrix, signs), [[2, 0, 0], [0, 3, 0], [0, 0, 7]])
        self.assertEqual(average(matrix, group), [[4, 0, 0], [0, 4, 0], [0, 0, 4]])

    def test_zero_unit_and_reflection(self):
        self.assertEqual(potential(0), 0)
        self.assertAlmostEqual(potential(1), 0.25, delta=1e-8)
        for n in (16, 32, 64, 128):
            self.assertEqual(scalar_difference(n, 0), 0)
            self.assertAlmostEqual(scalar_difference(n, 1), scalar_difference(n, n-1))

    def test_finite_remainder_in_I(self):
        planar = {t: potential(t) for t in range(1, 17)}
        for n in (16, 32, 64, 128):
            for t in range(1, n // 8 + 1):
                with self.subTest(n=n, t=t):
                    error = abs(scalar_difference(n, t) - planar[t] / 2)
                    self.assertLess(error, (t / n) * (1 + log(n / t)))


if __name__ == "__main__":
    main()
