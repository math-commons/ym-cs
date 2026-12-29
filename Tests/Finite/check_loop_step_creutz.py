"""Finite algebra and Green-function checks for WILSON-CONTINUUM.md §§21–28.

The positive transfer and Wilson moments use the project's sign convention.
The Green tests use only a Gaussian comparison, never a sampled signed law.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import asinh, expm1, pi, sin, sinh, sqrt
from random import Random
from unittest import TestCase, main

from check_loop_step_contact import T, I2, A as alternate, eye, tr, mul, adj, \
    scale, add, kron, random_su


def embed(a):
    return [[1] + [0]*4] + [[0] + row for row in a]


def gate(a):
    return [[0]*5] + [[x/sqrt(2)] + [0]*4 for row in a for x in row]


def delta(f, i, h, n):
    row = [f[i+h*k] for k in range(n+1)]
    for _ in range(n):
        row = [v-u for u,v in zip(row,row[1:])]
    return row[0]


def mixed(N, n, m, L):
    """One-link mixed difference of the Gaussian rectangular scalar.

    Inverse temporal frequency is summed exactly by periodic images.
    z = 1 here, and X,Y are measured in units of L at the stencil center.
    """
    a = range(N//2 + 1)
    count = [1 if 2*k in (0,N) else 2 for k in a]
    h = [sin(pi*k/N)**2 for k in a]
    s = 0
    for i,j in product(a,repeat=2):
        if not (i or j):
            continue
        omega = 2*asinh(sqrt(h[i]+h[j]))
        green = (1 + 2/expm1(N*omega))/(2*sinh(omega)) if N*omega < 700 \
            else 1/(2*sinh(omega))

        def inc(k,t):
            return sin(pi*k*(2*t+1)/N)*sin(pi*k/N)

        def line(k,t):
            return inc(k,t)/h[k] if k else 2*t+1

        x = 4*(line(i,n)*inc(j,m) + inc(i,n)*line(j,m))
        s += count[i]*count[j]*x*green
    return 1.5*L*s/N**2


class Creutz(TestCase):
    def test_color_orientation(self):
        rng = Random(511)
        for n in range(3,9):
            P,Q,R = [[random_su(rng) for _ in range(n)] for _ in range(3)]
            for width in range(1,n):
                U = eye(5)
                for i in range(n):
                    action = gate(P[0]) if i == 0 else \
                        adj(gate(P[i])) if i == width else eye(5)
                    right = [list(x) for x in zip(*R[i])]
                    U = mul(embed(kron(adj(Q[i]),right)),action,U)
                actual = tr(mul(adj(P[width]),adj(mul(*Q[:width])),
                                P[0],mul(*R[:width])))/2
                self.assertAlmostEqual(abs(tr(U)-actual),0,places=12)

    def test_both_endpoints_and_zero_spectrum(self):
        rng = Random(512)
        eig = [0,0.1,0.5,1.25]
        U = [[rng.random()+1j*rng.random() for _ in eig] for _ in eig]
        S = [[x if i==j else 0 for j in range(4)] for i,x in enumerate(eig)]
        for n in range(3,12):
            for w in range(1,n):
                gates = [U]+[S]*(w-1)+[adj(U)]+[S]*(n-w-1)
                value = tr(mul(*reversed(gates)))
                table = sum(abs(U[i][j])**2*u**(w-1)*v**(n-w-1)
                            for i,u in enumerate(eig) for j,v in enumerate(eig))
                self.assertAlmostEqual(abs(value-table),0,places=10)

    def test_centered_mesh(self):
        n = 34
        table = [(3,2,6),(1,0,3),(6,5,0),(2,3,3),(4,1,7)]
        constant = 10**29
        f = [sum(c*u**r*v**(n-r) for c,u,v in table)-constant for r in range(n+1)]
        for m in range(1,7):
            for h in range(1,n//(2*m)+1):
                for r in range(n-2*m*h+1):
                    fine = delta(f,r+(h-1)*m,1,2*m)
                    wide = delta(f,r,h,2*m)
                    self.assertGreaterEqual(fine,0)
                    self.assertLessEqual(h**(2*m)*fine,wide)
                    self.assertLessEqual(wide,4**m*max(map(abs,f[r:r+2*m*h+1])))

    def test_scaled_gaussian_creutz(self):
        for N,n,m,L in [(192,16,20,16),(256,24,16,20),(320,22,29,18)]:
            X,Y = (n+0.5)/L, (m+0.5)/L
            expected = (3/(2*pi))*sqrt(X*X+Y*Y)/(X*Y)
            self.assertLess(abs(mixed(N,n,m,L)/expected-1),0.009)

    def test_bilinear_three_colors(self):
        # Cubature exact up to fourth powers in each real variable.
        nodes = [(-sqrt(3),1/6),(0,2/3),(sqrt(3),1/6)]
        for u,v in product((0.1,0.75),(-1,0.25,0.5)):
            ax = ay = axy = 0
            for entry in product(nodes,repeat=6):
                z = [t for t,_ in entry]
                p = 1
                for _,w in entry:
                    p *= w
                x = -0.5*sum(t*t for t in z[:3])
                y = -0.5*sum((u*t+v*s)**2 for t,s in zip(z[:3],z[3:]))
                ax += x*p
                ay += y*p
                axy += x*y*p
            self.assertAlmostEqual(axy-ax*ay,1.5*u*u,places=11)

    def test_four_offset_mean(self):
        # Exact zero-mode calculation in position space, including a gradient.
        rng = Random(514)
        l,m = 3,2
        n = l*m
        counts = Counter(a+b-c-d for a,b,c,d in product(range(l),repeat=4))
        walks = [(r,counts[r[0]]*counts[r[1]]*counts[r[2]])
                 for r in product(counts,repeat=3)]
        grid = list(product(range(m),repeat=3))
        fine = list(product(range(n),repeat=3))
        for i in range(3):
            u = {x:rng.randint(-9,9) for x in fine}
            leg = {x:rng.randint(-9,9) for x in grid}
            out = 0
            for x in grid:
                y = tuple((x[j]+(i==j)) % m for j in range(3))
                out += leg[x]-leg[y]
                out += Fraction(sum(w*u[tuple((l*x[j]+r[j]+s*(i==j))%n
                                               for j in range(3))]
                                    for r,w in walks for s in range(l)),l**12)
            self.assertEqual(out/m**2,Fraction(sum(u.values()),n**2))

    def test_seam_projector(self):
        # The quaternion subgroup is a two-copy averaging design here.
        rng = Random(515)
        basis = [I2,*T]
        S = scale(0.25,add(*(kron(U,U) for U in basis)))
        self.assertEqual(S,alternate)
        for _ in range(25):
            X,Y = random_su(rng),random_su(rng)
            pair = sum(tr(mul(X,U))*tr(mul(adj(U),Y)) for U in basis)/16
            self.assertAlmostEqual(abs(pair-tr(mul(X,Y))/8),0,places=13)
            # A common frame applied anywhere inside the segment drops out.
            Z = random_su(rng)
            frame = mul(kron(Z,Z),S)
            self.assertLess(max(abs(x-y) for row,col in zip(frame,S)
                                for x,y in zip(row,col)),1e-13)


if __name__ == "__main__":
    main()
