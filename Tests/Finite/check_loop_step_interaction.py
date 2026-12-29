"""Finite checks for the winding subtraction and interaction window."""
from fractions import Fraction
from math import asinh, exp, fsum, pi, sin, sinh
from random import Random
import unittest

from check_loop_step_scaling import (add, d, deform, dot, inverse, mhat,
                                     moment, qmul, scale, sub, weights)


def mul(x, y):
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*y)] for row in x]


def plus(x, y):
    return [list(map(sum, zip(a, b))) for a, b in zip(x, y)]


def trace(x):
    return sum(row[i] for i, row in enumerate(x))


def powers(x, n):
    p = [[[int(i == j) for i in range(len(x))] for j in range(len(x))]]
    for _ in range(n):
        p.append(mul(p[-1], x))
    return p


def double(p, n, j):
    return sum(trace(mul(mul(j, p[i]), mul(j, p[n-i]))) for i in range(n))


def h(L, t, theta):
    n = max(512, 64*L, 16*t)
    dx = pi/n

    def f(i):
        if not i:
            return 0.
        u = dx*i
        v = 2*asinh(sin(u/2))
        m = mhat(u, L)
        return (1-m)*(1-theta+theta*m)*exp(-t*v)/sinh(v)
    return (f(n)+fsum((4 if i % 2 else 2)*f(i)
                       for i in range(1, n))) * dx/(6*pi)


def ambient(x, y, w):
    """Two neighboring x gaps with one varied y link at the common end."""
    o = (1., 0., 0., 0.)
    r = {i: inverse(y) if i > 0 else o for i in w}
    l = {i: y if i > 0 else o for i in w}
    r[0] = x
    return scale(qmul(deform(r, w, 1.), deform(l, w, 1.)), (3-dot(x, x))/2)


class InteractionTests(unittest.TestCase):

    def test_indefinite_covariance(self):
        rng = Random(1946)
        for dim in (2, 3, 5):
            for n in (1, 2, 5):
                N = 2*n
                A = [[rng.randrange(-3, 4) for i in range(dim)] for j in range(dim)]
                T = plus(A, list(zip(*A)))
                T[0][0], T[1][1] = 3, -3
                p = powers(T, N)
                Q = [[int(i == j and j > 0) for i in range(dim)] for j in range(dim)]
                Z = trace(p[N])
                q = Fraction(trace(mul(Q, p[N])), Z)
                J = [[x-(q if i == j else 0)
                      for i, x in enumerate(row)] for j, row in enumerate(Q)]
                B = plus(mul(T, J), mul(J, T))
                cost = double(p, N, J)
                self.assertEqual(cost, double(p, N, Q)-q*q*N*Z)
                squares = 0
                for i in range(n):
                    mat = mul(p[i], mul(B, p[n-1-i]))
                    squares += sum(x*x for row in mat for x in row)
                self.assertEqual(2*cost, squares)
                self.assertGreaterEqual(cost, 0)

    def test_two_resolvents(self):
        for L in (2, 4, 9, 16):
            c = h(L, 0, .5)
            self.assertAlmostEqual(2*c, moment(L, 0), delta=1e-10)
            w2 = fsum(x*x for x in weights(L).values())
            for t in (1, 4, L, 16*L):
                cross = h(L, t, .5)
                error = d(t)-2*(c-cross)
                self.assertAlmostEqual(h(L, t, 0.)+h(L, t, 1.), 2*cross)
                self.assertGreaterEqual(cross, 0)
                self.assertLessEqual(cross, c)
                self.assertGreaterEqual(error, -1e-10)
                self.assertLessEqual(error, t*w2/2+1e-10)
            # Eighth-order falloff when the lag is large.
            self.assertLessEqual(h(L, 16*L, .5), h(L, 8*L, .5)/150)

    def test_ambient_cancellation(self):
        o = (1., 0., 0., 0.)
        for L in (2, 3, 8):
            w = weights(L)
            eps = 1.e-5
            for j in range(4):
                unit = tuple(float(i == j) for i in range(4))
                e = scale(unit, eps)
                diff_y = sub(ambient(o, add(o, e), w), ambient(o, sub(o, e), w))
                diff_x = sub(ambient(add(o, e), o, w), ambient(sub(o, e), o, w))
                target = scale(unit, w[0] if j else 0.)
                self.assertLess(max(map(abs, scale(diff_y, .5/eps))), 2.e-9)
                self.assertLess(max(map(abs, sub(scale(diff_x, .5/eps), target))), 2.e-9)


if __name__ == "__main__":
    unittest.main()
