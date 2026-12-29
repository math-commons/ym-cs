"""Exact normalized SU(2) commutator moments by rational degree-four cubature."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase
import unittest


def mul(x, y):
    a, b, c, d = x
    u, v, w, z = y
    return (a*u-b*v-c*w-d*z, a*v+b*u+c*z-d*w,
            a*w+c*u+d*v-b*z, a*z+d*u+b*w-c*v)


def star(x):
    return (x[0], -x[1], -x[2], -x[3])


def surface():
    for i in range(4):
        for sign in [-1,1]:
            yield tuple(F(sign) if j==i else F(0) for j in range(4))
    yield from product([F(-1,2),F(1,2)],repeat=4)


P = tuple(surface())


def word(x,y):
    return mul(mul(x,y),mul(star(x),star(y)))[0]


def mix(u, v):
    # Quaternion half-trace form of the commutator.
    a, b, c = u[1:]
    x, y, z = v[1:]
    return 1-2*((a*y-b*x)**2+(a*z-c*x)**2+(b*z-c*y)**2)


class WordTests(TestCase):
    def test_surface_moments(self):
        self.assertEqual(len(P),24)
        self.assertEqual(len(set(P)),24)
        for x in P:
            self.assertEqual(mul(x,star(x)),(1,0,0,0))
        # Sign/permutation invariance makes these the complete even moments
        # through order four. Uniform on S^3 has E x_i^4=3/(4*6).
        self.assertEqual(sum(x[0]**2 for x in P)/24,F(1,4))
        self.assertEqual(sum(x[0]**4 for x in P)/24,F(1,8))
        self.assertEqual(sum(x[0]**2*x[1]**2 for x in P)/24,F(1,24))

    def test_moments(self):
        values = []
        for x,y in product(P,repeat=2):
            a = word(x,y)
            self.assertEqual(a,mix(x,y))
            values.append(a)
        self.assertEqual(min(values),-1)
        self.assertEqual(max(values),1)
        mean = sum(values)/len(values)
        square = sum(a*a for a in values)/len(values)
        self.assertEqual(mean,F(1,4))
        self.assertEqual(square,F(1,3))
        self.assertEqual(square-mean**2,F(13,48))
        self.assertEqual(mean**2,F(1,16))


if __name__=="__main__":
    unittest.main()
