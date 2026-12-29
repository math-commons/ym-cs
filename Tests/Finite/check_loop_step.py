"""Independent checks for WILSON-STEP.md using the standard library.

The cubature tests use two temporal links with exactly four changed rows
each in one Wilson determinant and no shared face. The remaining field is
held fixed. They are diagnostics of the conditional formulas only.
"""
from argparse import ArgumentParser
from itertools import product
from math import sqrt, sin, cos, pi, exp
from pathlib import Path
from random import Random
import csv
import unittest

ROOT = Path(__file__).resolve().parent


def unit(a, b, c, d):
    z, w = complex(a, d), complex(c, b)
    return [[z, w], [-w.conjugate(), z.conjugate()]]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def adj(A):
    return [[z.conjugate() for z in col] for col in zip(*A)]


def mul(A, B):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*B)] for r in A]


def pivot(A, inverse=False):
    n = len(A)
    I = eye(n) if inverse else [[] for _ in range(n)]
    M = [r + s for r, s in zip(A, I)]
    d = 1
    for i in range(n):
        q = max(range(i, n), key=lambda j: abs(M[j][i]))
        if i != q:
            M[i], M[q] = M[q], M[i]
            d = -d
        a = M[i][i]
        if abs(a) < 1.e-14:
            if inverse:
                raise ValueError("singular base point")
            return 0j
        d *= a
        M[i] = [x / a for x in M[i]]
        indices = range(n) if inverse else range(i+1, n)
        for j in indices:
            if i != j and M[j][i]:
                c = M[j][i]
                M[j] = [x-c*y for x, y in zip(M[j], M[i])]
    if inverse:
        return [r[n:] for r in M], d
    return d


GAMMA = ([[0, -1j], [1j, 0]], [[0, -1], [-1, 0]], [[1, 0], [0, -1]])
GEN = tuple(unit(0, int(i == 0), int(i == 1), int(i == 2)) for i in range(3))


def sample(shape, seed=135, amplitude=0.006):
    rng = Random(seed)
    def link():
        v = [amplitude*rng.gauss(0, 1) for _ in range(3)]
        return unit(sqrt(1-sum(x*x for x in v)), *v)
    return {(x, j): link() for x in product(*(range(n) for n in shape)) for j in range(3)}


def shifted(shape, x, j, t=1):
    y = list(x)
    y[j] = (x[j]+t) % shape[j]
    return tuple(y)


def index(shape, x, color, spin):
    return 4*((x[0]*shape[1]+x[1])*shape[2]+x[2]) + 2*color + spin


def dirac(shape, U):
    n = 4*shape[0]*shape[1]*shape[2]
    D = [[2*int(i == j) for j in range(n)] for i in range(n)]
    for (x, r), A in U.items():
        y = shifted(shape, x, r)
        seam = -1 if y[r] == 0 else 1
        for i, j, p, q in product(range(2), repeat=4):
            a, b = index(shape, x, i, p), index(shape, y, j, q)
            z = seam * A[i][j]
            D[a][b] -= z * ((p == q)-GAMMA[r][p][q])/2
            D[b][a] -= z.conjugate() * ((p == q)+GAMMA[r][q][p])/2
    return D


def staple(shape, U, e):
    x, r = e
    y = shifted(shape, x, r)
    paths = []
    for j in range(3):
        if j == r:
            continue
        xp = shifted(shape, x, j)
        xm = shifted(shape, x, j, -1)
        ym = shifted(shape, y, j, -1)
        paths.append(mul(mul(U[x, j], U[xp, r]), adj(U[y, j])))
        paths.append(mul(mul(adj(U[xm, j]), U[xm, r]), U[ym, j]))
    A = [[sum(P[i][j] for P in paths)/4 for j in range(2)] for i in range(2)]
    h = sqrt(sum(abs(v)**2 for v in A[0]))
    return [[z/h for z in row] for row in A], h


class Pair:
    def __init__(self, seed=135):
        self.shape = (2, 2, 4)
        self.links = [((0, 0, t), 2) for t in (1, 3)]
        U = sample(self.shape, seed)
        self.h = []
        self.rows = []
        for e in self.links:
            U[e], h = staple(self.shape, U, e)
            self.h.append(h)
            z = e[0]
            w = shifted(self.shape, z, 2)
            self.rows.extend(index(self.shape, z, i, 1) for i in range(2))
            self.rows.extend(index(self.shape, w, i, 0) for i in range(2))
        self.V = U
        D = dirac(self.shape, U)
        self.G, self.det = pivot(D, inverse=True)
        self.trace = [[self.current(idx, E) for E in GEN] for idx in range(2)]

    def update(self, idx, T):
        # D(X V) - D(V) with T = X-I. Each changed row acts on two colors.
        U = self.V[self.links[idx]]
        z = self.links[idx][0]
        w = shifted(self.shape, z, 2)
        sign = 1 if w[2] == 0 else -1
        A = mul(T, U)
        out = []
        for site, spin, block in ((w, 1, A), (z, 0, adj(A))):
            rows = [index(self.shape, site, k, spin) for k in range(2)]
            for i in range(2):
                out.append([sum(sign * block[i][k] * self.G[rows[k]][j]
                                for k in range(2)) for j in self.rows])
        return out

    def current(self, idx, E):
        W = self.update(idx, E)
        return sum(W[i][4*idx+i] for i in range(4))

    def compressed(self, slot, y):
        A = self.update(slot, unit(*y))
        for j in range(4):
            A[j][4*slot+j] += 1
        return A

    def direct_ratio(self, answers):
        U = self.V.copy()
        for e, (s, *v) in zip(self.links, answers):
            U[e] = mul(unit(1+s, *v), U[e])
        return pivot(dirac(self.shape, U))/self.det


def nodes():
    # Exact on angular polynomials of degree at most five. The remaining
    # radial polynomial is integrated by six interpolation coefficients.
    axis = [([sgn * int(i == j) for j in range(3)], 1/15)
            for sgn in (-1, 1) for i in range(3)]
    corners = [([x/sqrt(3) for x in v], 3/40) for v in product((-1, 1), repeat=3)]
    for i in range(1, 7):
        a = pi*i/7
        for v, w in axis + corners:
            yield i-1, w, (cos(a)-1, *(sin(a)*x for x in v))


def radial(rate, steps=2048):
    x = [cos(pi*i/7) for i in range(1, 7)]
    denominators = [1.0]*6
    for i, j in product(range(6), repeat=2):
        if i != j:
            denominators[i] *= x[i]-x[j]
    values = [0.0]*6
    mass = 0.0
    for step in range(steps):
        angle = pi*(step+0.5)/steps
        s = cos(angle)
        w = exp(rate*(s-1))*sin(angle)**2
        if w < 1.e-40:
            continue
        mass += w
        for i in range(6):
            t = w
            for j in range(6):
                if i != j:
                    t *= s-x[j]
            values[i] += t/denominators[i]
    return [v/mass for v in values]


class Rule:
    def __init__(self, pair):
        self.pair = pair
        self.points = list(nodes())
        a, b = [[pair.compressed(idx, y) for _, _, y in self.points] for idx in range(2)]
        self.det = [[pivot(x+y) for y in b] for x in a]

    def integrate(self, beta, steps=2048):
        r, s = [radial(4*beta*h, steps) for h in self.pair.h]
        mass = 0j
        f, g = [0j]*4, [0j]*4
        cross = [[0j]*4 for _ in range(4)]
        for (i, u, y), row in zip(self.points, self.det):
            for (j, v, z), det in zip(self.points, row):
                q = det*(r[i]*u*s[j]*v)
                mass += q
                for c in range(4):
                    f[c] += y[c]*q
                    g[c] += z[c]*q
                    for d in range(4):
                        cross[c][d] += y[c]*z[d]*q
        f = [a/mass for a in f]
        g = [a/mass for a in g]
        cov = [cross[c][d]/mass-f[c]*g[d] for c, d in product(range(4), repeat=2)]
        return mass, f, g, cov

    def panel(self, beta):
        mass, f, g, cov = self.integrate(beta)
        scalar, vector = [], []
        for h, row, curr in zip(self.pair.h, (f, g), self.pair.trace):
            scalar.append(abs(row[0] + 3/(8*beta*h)))
            vector.extend(abs(v - j/(4*beta*h)) for v, j in zip(row[1:], curr))
        return (beta, abs(mass), beta*abs(mass-1), beta**2*max(scalar),
                beta**2*max(vector), beta**2*max(map(abs, cov)))


class Shell(unittest.TestCase):
    def test_compressed_ratio(self):
        pair = Pair()
        points = list(nodes())
        for a, b in [(7, 19), (11, 66), (54, 38), (24, 45), (77, 4)]:
            q = [points[j][2] for j in (a, b)]
            dp = pair.compressed(0, q[0])+pair.compressed(1, q[1])
            self.assertLess(abs(pivot(dp)-pair.direct_ratio(q)), 3.e-12)

    def test_current(self):
        p = Pair()
        e = 1.e-4
        for idx, r in product(range(2), range(3)):
            def eval_at(angle):
                q = [(0, 0, 0, 0)]*2
                q[idx] = (cos(angle)-1, *(sin(angle)*int(i == r) for i in range(3)))
                return p.direct_ratio(q)
            m = (eval_at(e)-eval_at(-e))/(2*e)
            self.assertLess(abs(m-p.trace[idx][r]), 2.e-9)

    def test_cubature(self):
        rule = Rule(Pair())
        for beta in (8, 64, 256):
            r, s = [rule.integrate(beta, n) for n in (1024, 2048)]
            for a, b in zip([r[0]]+r[1]+r[2]+r[3], [s[0]]+s[1]+s[2]+s[3]):
                self.assertLess(abs(a-b), 3.e-12)
            _, _, mass, scalar, vector, pair = rule.panel(beta)
            self.assertLess(max(mass, scalar, vector, pair), 10)

    def test_six_frame(self):
        rng = Random(371)
        states = [(1, 0), (0, 1)] + [(1/sqrt(2), a/sqrt(2)) for a in (1, -1, 1j, -1j)]
        for _ in range(80):
            v = [complex(rng.random()-.5, rng.random()-.5) for j in range(2)]
            scale = sqrt(sum(abs(x)**2 for x in v))
            v = [x/scale for x in v]
            acc = [0j, 0j]
            for u in states:
                z = sum(a.conjugate()*b for a, b in zip(u, v))
                y = (3-abs(z)**2)*z/2
                self.assertLessEqual(abs(y), 1.0000000001)
                for j in range(2):
                    acc[j] += u[j]*y/6
            self.assertLess(max(abs(x-7*y/12) for x, y in zip(acc, v)), 1.e-14)


if __name__ == "__main__":
    arg = ArgumentParser()
    arg.add_argument("--write", action="store_true", help="refresh loop-step-conditional.csv")
    opt = arg.parse_args()
    if opt.write:
        rule = Rule(Pair())
        with (ROOT/"loop-step-conditional.csv").open("w", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(["beta", "mass_modulus", "beta_times_mass_error",
                             "beta2_scalar_remainder", "beta2_vector_remainder",
                             "beta2_largest_covariance"])
            for beta in (8, 16, 32, 64, 128, 256, 512, 1024):
                writer.writerow(rule.panel(beta))
    unittest.main(argv=["check_loop_step.py"])
