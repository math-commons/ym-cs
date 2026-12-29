"""Independent finite-dimensional tests for WILSON-CONTINUUM.md §§9–12.

These check color algebra, frame changes, the bare propagator, normalizations
and the lattice constant. No simulation of the interacting measure is used.
"""
from cmath import exp as cexp
from itertools import product
from math import asinh, cos, exp, expm1, log, pi, sin, sinh, sqrt
from random import Random
from unittest import TestCase, main


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def add(*matrices):
    return [[sum(col) for col in zip(*row)] for row in zip(*matrices)]


def scale(c, A):
    return [[c * x for x in row] for row in A]


def mul(A, *matrices):
    for B in matrices:
        A = [[sum(x*y for x, y in zip(row, col))
              for col in zip(*B)] for row in A]
    return A


def adj(A):
    return [[z.conjugate() for z in col] for col in zip(*A)]


def kron(A, B):
    return [[x*y for x in row for y in col] for row in A for col in B]


def tr(A):
    return sum(row[i] for i, row in enumerate(A))


def random_su(rng):
    x = [rng.gauss(0, 1) for _ in range(4)]
    d = sqrt(sum(v*v for v in x))
    a,b,c,e = (v/d for v in x)
    return [[a+1j*e, c+1j*b], [-c+1j*b, a-1j*e]]


I2, I4 = eye(2), eye(4)
T = ([[0,1],[-1,0]], [[0,1j],[1j,0]], [[1j,0],[0,-1j]])
J = [add(kron(t,I2),kron(I2,t)) for t in T]
G = add(*(kron(t,t) for t in T))
K = add(G,scale(-3,I4))
P = scale(-0.25,K)
A = add(I4,scale(-1,P))


def gate(x):
    return add(A,scale(exp(-4*x),P))


def h_image(n,t):
    def term(j):
        w = 2*asinh(sin(pi*j/n))
        return (exp(-w*t)+exp(-w*(n-t))) / (-2*n*sinh(w)*expm1(-n*w))
    return (1-1/n**2)/12-t*(n-t)/(2*n*n)+sum(term(j) for j in range(1,n))


def h_direct(n,t):
    return sum(cos(2*pi*t*k/n)/(4*(sin(pi*j/n)**2+sin(pi*k/n)**2))
               for j,k in product(range(n),repeat=2) if j or k) / (n*n)


def square_current(n):
    m = n//8
    q = {(j,0,0):1 for j in range(m)}
    q.update({(j,m,0):-1 for j in range(m)})
    q.update({(m,j,1):1 for j in range(m)})
    q.update({(0,j,1):-1 for j in range(m)})
    return q


def Q_fourier(n,t):
    # Unit z. Brute spatial current and three-frequency resolvent.
    q = square_current(n)
    res = 0
    for p,r in product(range(n),repeat=2):
        if p == r == 0:
            continue
        J = [sum(sign*cexp(2j*pi*(p*x+r*y)/n)
                 for (x,y,j),sign in q.items() if j==axis) for axis in (0,1)]
        s = sin(pi*p/n)**2+sin(pi*r/n)**2
        res += sum(abs(a)**2 for a in J)*sum(
            cos(2*pi*t*k/n)/(4*(s+sin(pi*k/n)**2)) for k in range(n))
    return res/n**4


def Q_image(n,t):
    # Analytically sum the temporal frequency and both side orientations.
    res = 0
    for p,r in product(range(n),range(1,n)):
        s = sqrt(sin(pi*p/n)**2+sin(pi*r/n)**2)
        w = 2*asinh(s)
        side = sin(pi*p/8)/sin(pi*p/n) if p else n/8
        pair = side**2 * 4*sin(pi*r/8)**2
        res += pair*(exp(-w*t)+exp(-w*(n-t))) / (-sinh(w)*expm1(-n*w))
    return res/n**3


def D(t,n=8192):
    # Simpson rule after performing one planar integral analytically.
    def f(j):
        if not j:
            return t
        w = 2*asinh(sin(pi*j/(2*n)))
        return -expm1(-t*w)/sinh(w)
    return (f(0)+f(n)+sum((4 if j%2 else 2)*f(j)
                          for j in range(1,n)))/(6*n)


class ContactTests(TestCase):
    def assertMat(self,X,Y,tol=1e-11):
        self.assertLess(max(abs(x-y) for r,s in zip(X,Y) for x,y in zip(r,s)),tol)

    def test_pauli(self):
        self.assertMat(mul(A,A),A)
        self.assertMat(mul(P,P),P)
        self.assertMat(mul(P,A),scale(0,I4))
        self.assertEqual((tr(A),tr(P)),(1,3))
        self.assertMat(add(*(mul(j,j) for j in J)),scale(2,K))
        for s,t in product((-0.125,0,0.4,4.0),repeat=2):
            V = mul(gate(s),gate(t))
            self.assertMat(V,gate(s+t))
            self.assertMat(add(*(mul(j,V,j) for j in J)),scale(2,mul(V,K)))
            self.assertAlmostEqual(exp(3*s)*tr(gate(s))/4,
                                   (exp(3*s)+3*exp(-s))/4,places=9)

    def test_frame(self):
        rng = Random(9341)
        for n in range(2,12):
            X = [random_su(rng) for _ in range(n)]
            C = [random_su(rng) for _ in range(n)]
            rotated = [mul(C[i],X[i],adj(C[(i+1)%n])) for i in range(n)]
            self.assertAlmostEqual(tr(mul(*X)),tr(mul(*rotated)))
            for c in C:
                U = kron(c,c)
                self.assertMat(mul(U,G,adj(U)),G)
                self.assertMat(mul(U,A),A)
            s = [rng.uniform(-0.08,0.25) for _ in range(n)]
            V = mul(*(mul(kron(x,x),gate(y)) for x,y in zip(X,s)))
            self.assertMat(V,mul(kron(mul(*X),mul(*X)),gate(sum(s))))

    def test_asymmetric_clearing(self):
        # Commuting one-leg generators through an asymmetric interval
        # is only approximate. The noncommuting error is linear at zero.
        for s in (-0.01,-1e-7,0.0,1e-7,0.08):
            M = add(*(mul(kron(t,I2),gate(s),kron(I2,t)) for t in T))
            self.assertMat(M,mul(G,gate(s)),1e-14+20*abs(s))
            if s:
                self.assertGreater(abs(M[0][0]-mul(G,gate(s))[0][0]),abs(s))

    def test_interval(self):
        # Covariance rows can have negative sums. PSD controls the
        # negative part of an interval sum by its crossing pairs.
        rng = Random(2718)
        U = [[rng.uniform(-1,1) for _ in range(3)] for _ in range(10)]
        Q = mul(U,adj(U))
        s = [sum(row) for row in Q]
        self.assertLess(min(s),0)
        for i,n in product(range(10),range(1,11)):
            I = {(i+j)%10 for j in range(n)}
            out = sum(abs(Q[a][b]) for a in I for b in range(10) if b not in I)
            self.assertGreaterEqual(sum(s[a] for a in I)+out,-1e-12)

    def test_images(self):
        for n in (16,32):
            vals = []
            for t in range(1+n//2):
                self.assertAlmostEqual(h_direct(n,t),h_image(n,t),places=11)
                q = Q_image(n,t)
                self.assertAlmostEqual(Q_fourier(n,t),q,places=11)
                self.assertGreater(q,0)
                vals.append(q)
            self.assertTrue(all(x > y for x,y in zip(vals,vals[1:])))

    def test_lattice_constant(self):
        self.assertEqual(D(0),0)
        self.assertAlmostEqual(D(1),1/4,places=12)
        gamma = 0.5772156649015328606
        c = (gamma+1.5*log(2))/(2*pi)
        for t in [8,16,32,64,128]:
            err = abs(D(t,32768)-log(t)/(2*pi)-c)
            self.assertLess(err,0.02/t**2)
            self.assertLess(abs(h_image(65536,t)-h_image(65536,0)+D(t,32768)),
                            2*(t/65536)**2)


if __name__ == '__main__':
    main()
