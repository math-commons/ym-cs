"""Numerical and finite algebra checks for WILSON-STEP.md equations (23)-(61).

The lattice integrals, color algebra, coherent-kernel inequality and deformed
transport identities are checked separately. No signed lattice Monte Carlo
estimate or thermodynamic extrapolation is used.
"""
from argparse import ArgumentParser
from csv import writer
from functools import lru_cache
from itertools import product
from math import asinh, cos, exp, expm1, fsum, hypot, log, pi, sin, sinh, sqrt
from pathlib import Path
from random import Random
from unittest import TestCase
import unittest

ROOT = Path(__file__).resolve().parent
KAPPA = 0.57721566490153286060651209 + log(sqrt(8))


def dot(x, y):
    return fsum(a*b for a, b in zip(x, y))


def unit(x):
    n = sqrt(dot(x, x))
    return tuple(a/n for a in x)


def scale(x, a):
    return tuple(v*a for v in x)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def sub(x, y):
    return add(x, scale(y, -1))


def qmul(x, y):
    a, b, c, d = x
    u, v, w, z = y
    return (a*u-b*v-c*w-d*z, a*v+b*u+c*z-d*w,
            a*w+c*u+d*v-b*z, a*z+d*u+b*w-c*v)


def inverse(x):
    a, b, c, d = x
    return a, -b, -c, -d


def qexp(x):
    r = sqrt(dot(x, x))
    return (cos(r), *scale(x, sin(r)/r if r else 1.0))


def convolve(x, y):
    out = {}
    for i, a in x.items():
        for j, b in y.items():
            out[i+j] = out.get(i+j, 0.0) + a*b
    return out


def weights(L):
    p = {i: -(L-abs(i))/(L*L) for i in range(1-L, L)}
    p[0] += 1
    q = convolve(p, p)
    w = {k: -v for k, v in convolve(q, q).items()}
    w[0] += 1
    return w


def mhat(u, L):
    p = (sin(L*u/2)/(L*sin(u/2)))**2 if u else 1.0
    return 1-(1-p)**4


def deform(U, w, t):
    # Detour transport matrices at the far end are included in U_j.
    d = (0.0,)*4
    for j, value in U.items():
        d = add(d, scale(qmul(value, inverse(U[0])), w[j]))
    return qmul(qexp(scale(d[1:], t)), U[0])


def integral(f, eps=2e-13):
    def step(a, b, u, v, w, s, e, depth):
        m = 0.5*(a+b)
        l, r = f(0.5*(a+m)), f(0.5*(m+b))
        h = (b-a)/12
        s1, s2 = h*(u+4*l+v), h*(v+4*r+w)
        z = s1+s2-s
        if not depth or abs(z) <= 15*e:
            return s1+s2+z/15
        return step(a, m, u, l, v, s1, e/2, depth-1) + step(
            m, b, v, r, w, s2, e/2, depth-1)

    a, b = 0.0, pi
    u, v, w = f(a), f(pi/2), f(b)
    return step(a, b, u, v, w, pi*(u+4*v+w)/6, eps, 35)


@lru_cache(None)
def d(s):
    # Integrate the oscillatory frequency by its infinite-line resolvent,
    # leaving only a nonoscillatory integral over the other frequency.
    def f(x):
        if not x:
            return s
        w = 2*asinh(sin(x/2))
        return -expm1(-s*w)/sinh(w)
    return integral(f)/(2*pi)


def moment(L, s):
    # Alternatively integrate the other frequency first. Split around the
    # oscillations to rule out false convergence of the quadrature.
    n = 64 * max(L, s, 1)
    h = pi/n

    def f(i):
        if not i:
            return 0.0
        x = h*i
        q = sin(x/2)
        return (1-mhat(x, L)**2)*cos(s*x)/(q*sqrt(1+q*q))
    return h/(12*pi) * (f(n) + fsum((4 if i % 2 else 2)*f(i) for i in range(1,n)))


BASIS = list(product(range(2), repeat=4))


def singlet(i, j, k, l):
    return tuple(0.5*(x[j]-x[i])*(x[l]-x[k]) for x in BASIS)


V = singlet(0, 1, 2, 3)
Z = singlet(0, 2, 1, 3)
W = unit(sub(Z, scale(V, dot(V, Z))))


def color(i, j):
    def act(x):
        def swap(indices):
            tags = list(indices)
            tags[i], tags[j] = tags[j], tags[i]
            return tuple(tags)
        return sub(x, scale([x[BASIS.index(swap(b))] for b in BASIS], 2))
    return dot(V, act(V)), dot(W, act(W)), dot(V, act(W))


COUPLINGS = {(i, j): color(i, j) for i in range(4) for j in range(i+1, 4)}


def four(ts, perimeter, kernel=d):
    g = (0.0,)*3
    for (i, j), v in COUPLINGS.items():
        g = add(g, scale(v, kernel(abs(ts[i]-ts[j]))))
    a, b, c = scale(g, -perimeter)
    z, h = (a+b)/2, hypot((a-b)/2, c)
    return (exp(z+h)+exp(z-h))/16


def limit_four(ts, perimeter):
    return four(ts, perimeter, lambda x: log(x)/(2*pi))


def d1(s, perimeter):
    return 0.25*exp(-3*perimeter*d(s))


def draw_poly(rand):
    return [(rand.uniform(-1, 1), tuple(i for i in range(5) if rand.random()<.5))
            for _ in range(11)]


def all_derivatives(poly, point):
    out = {}
    for a, mask in poly:
        for flags in product(range(2), repeat=len(mask)):
            c, indices = a, ()
            for i, used in zip(mask, flags):
                if used:
                    indices = (*indices, i)
                else:
                    c *= point[i]
            out[indices] = out.get(indices, 0.) + c
    return out


def quadratic(M, z):
    return dot(z, [dot(row, z) for row in M])


class KernelTests(TestCase):
    def test_resolvent(self):
        self.assertEqual(d(0), 0.)
        self.assertAlmostEqual(d(1), .25, 12)
        self.assertAlmostEqual(d(2), 1-2/pi, 12)
        self.assertLess(abs(2*pi*d(65536)-log(65536)-KAPPA), 1.e-9)

    def test_multipole(self):
        for L in [2, 4, 8, 16]:
            w = weights(L)
            for power in range(8):
                self.assertAlmostEqual(fsum(v*(j/L)**power for j,v in w.items()),
                                       float(power == 0), 12)
            for u in [0., .05, .3, pi/2, 1.6, pi]:
                self.assertAlmostEqual(fsum(v*cos(u*j) for j,v in w.items()), mhat(u,L), 12)
        for L in [64, 128, 256]:
            self.assertAlmostEqual(moment(2*L, 0)-moment(L, 0), log(2)/(2*pi), 4)
            for s in [1, 2, 4, 7]:
                error = d(s) - (moment(L, 0)-moment(L, s))
                self.assertGreater(error, 0)
                self.assertLess(error, 2*(s/L)**2)

    def test_deformation(self):
        w = weights(4)
        r = Random(214)
        q = {j: unit(tuple(r.gauss(0, 1) for _ in range(4))) for j in w}
        v = {j: tuple(r.uniform(-1, 1) for _ in range(3)) for j in w}
        for t in [0.0, .37, 1.]:
            out = deform(q, w, t)
            rev = deform({j:inverse(y) for j,y in q.items()}, w,t)
            self.assertAlmostEqual(dot(out, out), 1, 13)
            self.assertLess(max(map(abs, sub(rev, inverse(out)))), 1e-13)
            eps = 1e-6
            p, m = [deform({j:qexp(scale(y, e)) for j,y in v.items()},w,t)
                    for e in [eps, -eps]]
            got = scale(sub(p,m), 0.5/eps)[1:]
            expected = scale(v[0], 1-t)
            for j,y in v.items():
                expected = add(expected, scale(y, t*w[j]))
            self.assertLess(max(map(abs, sub(got, expected))), 1.e-10)

    def test_kernel(self):
        r = Random(355)
        for beta in [0.5, 1., 4.]:
            f = draw_poly(r)
            points = [unit(tuple(r.random() for _ in range(5))) for _ in range(16)]
            deriv = [all_derivatives(f, x) for x in points]

            def entry(i, j):
                a, b = deriv[i], deriv[j]
                k = exp(beta*dot(points[i], points[j]))
                return k*(fsum(a[s]*b[s]/(beta**len(s)) for s in a if s)-(a[()]-b[()])**2)
            M = [[entry(i,j) for j in range(16)] for i in range(16)]
            for _ in range(40):
                z = [r.gauss(0,1) for _ in M]
                self.assertGreater(quadratic(M,z), -1.e-12)


class ContinuumTests(TestCase):
    def test_color(self):
        self.assertAlmostEqual(dot(V,W), 0, 15)
        self.assertAlmostEqual(dot(W,W), 1, 15)
        self.assertAlmostEqual(dot(V,V), 1, 15)
        for i in range(4):
            a = (0.,)*3
            for j in range(4):
                if i!=j:
                    a = add(a,COUPLINGS[min(i,j), max(i,j)])
            self.assertLess(max(map(abs, sub(a,(3.,3.,0.)))), 1e-13)
        self.assertAlmostEqual(four([3]*4, .6), 1/8, 14)
        for s in range(6):
            self.assertAlmostEqual(four([0,0,s,s], .6), (1+exp(-8*.6*d(s)))/16, 14)

    def test_near_collisions(self):
        p = 1.0
        a = 3*p/(4*pi)
        for h in [1.e-2,1.e-3,1.e-4]:
            v = limit_four((0,h,1,1+h), p)
            leading = (h**(-4*a)+h**(4*a/3))/16
            self.assertLess(abs(v-leading), h**(2-4*a))
        self.assertLess(abs(v-h**(-4*a)/16), 0.01)

    def test_scaled_limits(self):
        p = .9
        a = 3*p/(4*pi)
        ts = (0,1,3,5)
        m = 8192
        norm = (exp(KAPPA)*m)**a
        self.assertAlmostEqual(d1(m,p)*norm**2, .25, 8)
        self.assertAlmostEqual(four([m*t for t in ts],p)*norm**4,
                               limit_four(ts,p), 8)

    def test_reflection(self):
        pairs = [(1,2),(3,5),(1,8),(2,7),(4,6),(10,13)]
        r = Random(471)
        for p in [.3,.7,1.4]:
            for kernel in [four, limit_four]:
                M = [[kernel((-u,-v,x,y),p) for x,y in pairs] for u,v in pairs]
                for _ in range(100):
                    z = [r.uniform(-1,1) for _ in pairs]
                    self.assertGreaterEqual(quadratic(M,z), -1.e-13)


def table():
    p = .9
    a = 3*p/(4*pi)
    with (ROOT/"loop-step-scaling.csv").open("w",newline="") as stream:
        w = writer(stream,lineterminator="\n")
        w.writerow(["lag","d","two_point","scaled_two","scaled_four","four_limit"])
        for k in range(15):
            m = 2**k
            norm = (exp(KAPPA)*m)**a
            w.writerow([m,d(m),d1(m,p),d1(m,p)*norm**2,
                        four([0,m,3*m,5*m],p)*norm**4,limit_four([0,1,3,5],p)])


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write",action="store_true",help="refresh loop-step-scaling.csv")
    if parser.parse_args().write:
        table()
    unittest.main(argv=["check_loop_step_scaling.py"])
