"""Formula-level checks for the Wilson torus and spatial operator manuscript.

All computations use the Python standard library, with fixed deterministic seeds.
"""
from itertools import product
from math import asinh, cos, exp, expm1, fsum, gamma, log, pi, sin, sinh, sqrt
from random import Random
from unittest import TestCase, main

from check_loop_step_contact import T, I2, adj, kron, mul, tr, gate, random_su


def lattice(n,j,k):
    h = [sin(pi*r/n)**2 for r in range(n)]
    return fsum((1-cos(2*pi*(j*r+k*s)/n))/(4*(h[r]+h[s]))
                for r,s in product(range(n),repeat=2) if r or s)/n**2


def periodic(n,j,k):
    # Solve exactly the one-dimensional resolvent in the second direction.
    def entry(r):
        w = 2*asinh(sin(pi*r/n))
        a = exp(-w*k) + exp(-w*(n-k))
        return (1 + exp(-w*n) - a*cos(2*pi*r*j/n))/(-2*sinh(w)*expm1(-w*n))
    return k*(n-k)/(2*n*n) + fsum(entry(r) for r in range(1,n))/n


def potential(j,k,n=8192):
    # Composite midpoint quadrature on the half interval by symmetry.
    def entry(r):
        x = (r+0.5)/(2*n)
        w = 2*asinh(sin(pi*x))
        return (1-exp(-w*k)*cos(2*pi*j*x))/sinh(w)
    return fsum(entry(r) for r in range(n))/(2*n)


def crossed(A,B):
    return sum((-1)**(i+k)*A[2*i+1-l][2*j+1-k]*B[2*j+1-i][2*k+1-l]
               for i,j,k,l in product((0,1),repeat=4))/2


def F(s,t):
    return 1-0.75*(1-exp(-4*s))*(1-exp(-4*t))


class Torus(TestCase):
    def test_finite_potential(self):
        for n in (4,9,14,19):
            for j,k in product(range(0,n,2),repeat=2):
                self.assertAlmostEqual(lattice(n,j,k),periodic(n,j,k),places=12)

    def test_radial_coefficient(self):
        constant = (0.5772156649015329+1.5*log(2))/(2*pi)
        self.assertAlmostEqual(potential(0,1),0.25,places=8)
        for j,k in ((0,50),(14,48),(30,40),(40,30),(50,0),(42,55)):
            r = sqrt(j*j+k*k)
            self.assertLess(abs(potential(j,k)-log(r)/(2*pi)-constant),1.3e-5)
            self.assertLess(abs(periodic(4096,j,k)-potential(j,k)),0.00011)

    def test_crossed_color(self):
        rng = Random(296)
        for _ in range(12):
            U,V,X,Y = [random_su(rng) for _ in range(4)]
            self.assertLess(abs(crossed(kron(U,X),kron(V,Y))
                                -tr(mul(U,V,adj(X),adj(Y)))/2),2e-14)
        for s,t in product((0,0.19,0.8,2,30),repeat=2):
            x = crossed(gate(s),gate(t))
            self.assertAlmostEqual(x.real,F(s,t),places=13)
            self.assertGreaterEqual(x.real,0.25-1e-15)
            self.assertLessEqual(x.real,1+1e-15)
        basis = [I2,*T]
        h = sum(tr(mul(U,V,adj(U),adj(V))) for U,V in product(basis,repeat=2))/32
        self.assertEqual(h,0.25)

    def test_crossed_edge(self):
        rng = Random(713)
        for _ in range(15):
            V,Y = random_su(rng),random_su(rng)
            self.assertLess(abs(crossed(gate(100),kron(V,Y))-tr(V)*tr(Y)/4),2e-14)

    def test_contact_graph(self):
        # Check leaf removal followed by a 2- or 3-cycle estimate at exponents
        # where squaring all kernels simultaneously could exceed integrability.
        rng = Random(714)
        n,m = 7,5
        for targets in ((1,0,0,1,3),(1,2,0,0,2),(3,2,1,4,3)):
            x = [[rng.random() for _ in range(n)] for _ in range(m)]
            f = [[rng.random() for _ in range(n)] for _ in range(m)]
            matrices = []
            limit = 1
            for i,j in enumerate(targets):
                K = [[min(abs(t-u),1-abs(t-u))**(-0.45) for u in x[j]] for t in x[i]]
                matrices.append(K)
                limit *= sqrt(max(sum(k*k for k in row) for row in zip(*K))/n)
                limit *= sqrt(sum(k*k for k in f[i])/n)
            total = 0
            for v in product(range(n),repeat=m):
                p = 1
                for i,j in enumerate(targets):
                    p *= f[i][v[i]] * matrices[i][v[i]][v[j]]
                total += p
            self.assertLessEqual(total/n**m,limit)

    def test_high_momentum_transform(self):
        # Remove the singularity s^(gamma-1) at zero exactly by s=w^4.
        from cmath import exp as cexp
        g = 0.25
        for u,v in ((1,0),(0.5,0.5),(1,2),(1.5,-0.7)):
            n,b = 3072,4
            amp = sum(cexp((-u+1j*v)*((r+0.5)*b/n)**4) for r in range(n))
            amp *= 4*b/(n*gamma(g))
            self.assertAlmostEqual(abs(amp)**2,(u*u+v*v)**(-g),places=11)


if __name__ == "__main__":
    main()
