"""Compare the four parts of the Gaussian remainder by exact integer arithmetic.

Use pulled-back covariances on one vector space, so transport of the open
legs is the identity. No commutativity, positivity of the three insertions
or simultaneous diagonalization is assumed. A second check uses direct
Gaussian moments on a chain of changing vector spaces.
See docs/continuum/PARITY-PROOF.md.
"""
from itertools import permutations, product
from random import Random
import unittest


def transpose(a):
    return tuple(zip(*a))


def add(*terms):
    return tuple(tuple(map(sum, zip(*rows))) for rows in zip(*terms))


def scale(r, a):
    return tuple(tuple(r * x for x in row) for row in a)


def mul(a, *terms):
    for b in terms:
        cols = transpose(b)
        a = tuple(tuple(sum(x * y for x, y in zip(row, col))
                        for col in cols) for row in a)
    return a


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def pair(a, b, c):
    acb = mul(a, c, b)
    return scale(2, add(acb, transpose(acb)))


def third(h, x, y, c):
    return scale(4, add(*(mul(a, c, b, c, d)
                          for a, b, d in permutations((h, x, y)))))


def states_and_increments(h, x, y, covs):
    # Quadratic entries H,X,Y are constant modulo additive constants.
    u = v = w = z = scale(0, h)
    states, increments = [], []
    for c in covs:
        states.append((u, v, w, z))
        pairs = ((h, u), (x, w), (y, v))
        increments.append(8 * trace(mul(h, c, x, c, y, c))
                          + sum(2 * trace(mul(a, c, b, c)) for a, b in pairs)
                          + trace(mul(z, c)))
        z = add(z, third(h, x, y, c), *(pair(a, b, c) for a, b in pairs))
        u, v, w = add(u, pair(x, y, c)), add(v, pair(h, x, c)), add(w, pair(h, y, c))
    return states, increments


def history(x, y, covs, states, increments, band, n, r):
    parts = [sum(val for j, val in enumerate(increments) if j not in band), 0, 0, 0]
    for j in band:
        _, v, w, z = states[j - n]
        c = covs[j]
        parts[1] += trace(mul(z, c))
        parts[2] += 2 * (trace(mul(x, c, w, c)) + trace(mul(y, c, v, c)))
        for i in range(j - n, j):
            _, v0, w0, _ = states[i - r]
            correction = add(pair(x, w0, covs[i]), pair(y, v0, covs[i]))
            parts[3] += trace(mul(correction, c))
    return parts


def partition(triangles, band, n, r):
    parts = [0] * 4
    for (xy, hx, hy), value in triangles.items():
        k, i, j = sorted((xy, hx, hy))
        if j not in band:
            parts[0] += value
        elif i < j - n:
            parts[1] += value
        elif i == j and k < j - n and xy != k:
            parts[2] += value
        elif i < j and k < i - r and xy != k:
            parts[3] += value
    return parts


class GaussianTail(unittest.TestCase):
    def test_isolated_edges(self):
        # Coordinates 0,1,2 carry XY,HX,HY respectively. The three
        # off-diagonal forms force exactly one assignment of the edges
        # in tr(H C_hx X C_xy Y C_hy), even if two labels coincide.
        def edge(i, j):
            return tuple(tuple(int((a, b) in ((i, j), (j, i))) for b in range(3))
                         for a in range(3))

        h, x, y = edge(1, 2), edge(0, 1), edge(0, 2)
        for labels in product(range(7), repeat=3):
            covs = [tuple(tuple(int(i == j and labels[i] == k) for j in range(3))
                          for i in range(3)) for k in range(7)]
            states, increments = states_and_increments(h, x, y, covs)
            self.assertEqual(increments, [8 * int(k == max(labels)) for k in range(7)])
            for band in (range(3, 5), range(1, 5)):
                for n in range(band.start + 1):
                    for r in range(band.start - n + 1):
                        with self.subTest(labels=labels, band=band, n=n, r=r):
                            parts = history(x, y, covs, states, increments, band, n, r)
                            self.assertEqual(parts, partition({labels: 8}, band, n, r))
                            xy, hx, hy = labels
                            # An old XY alone is retained, including equal closing labels.
                            if xy < min(hx, hy) and max(labels) in band and abs(hx - hy) <= n:
                                self.assertEqual(parts, [0] * 4)

    def test_geometric_exponents(self):
        # Section 6 of PARITY-PROOF. The first omitted label at the
        # upper end of the half-open band can give equality, even when
        # all three lengths are positive.
        tested = omitted = equal = 0
        for m in range(1, 12):
            for w in range(m + 1):
                for b in range(1, min(w, m - w) + 1):
                    band = range(w - b, w + b)
                    for n in range(w - b + 1):
                        for r in range(w - b - n + 1):
                            t = min(b, n, r)
                            for a, c, e in product(range(m + 1), repeat=3):
                                tested += 1
                                if not any(partition({(a, c, e): 1}, band, n, r)):
                                    continue
                                omitted += 1
                                da, dh, gap = abs(a - w), abs(max(c, e) - w), abs(c - e)
                                exponent = 2 * da + dh + gap
                                if da + dh >= t:
                                    shift = max(t - da, 0)
                                    self.assertGreaterEqual(exponent, t + da + abs(dh - shift) + gap)
                                else:
                                    self.assertEqual(exponent, t + 2 * da + dh + abs(gap - t))
                                if t > 0 and exponent == t:
                                    equal += 1
        self.assertEqual((tested, omitted, equal), (1476755, 1352717, 365))

    def test_partition(self):
        for seed in (5, 19, 31):
            rng = Random(seed)

            def rectangular(rank):
                return tuple(tuple(rng.randint(-3, 3) for _ in range(rank)) for _ in range(3))

            def symmetric():
                a = rectangular(3)
                return add(a, transpose(a))

            h, x, y = symmetric(), symmetric(), symmetric()
            m = 12
            roots = [rectangular(j % 3 + 1) for j in range(m + 1)]
            covs = [mul(a, transpose(a)) for a in roots]
            states, increments = states_and_increments(h, x, y, covs)
            full = add(*covs)
            self.assertEqual(sum(increments), 8 * trace(mul(h, full, x, full, y, full)))
            triangles = {(a, c, e): 8 * trace(mul(h, covs[c], x, covs[a], y, covs[e]))
                         for a, c, e in product(range(m + 1), repeat=3)}
            self.assertEqual(sum(triangles.values()), sum(increments))
            for w, b in ((4, 1), (7, 2), (8, 3), (10, 2)):
                band = range(w - b, w + b)
                for n in range(w - b + 1):
                    for r in range(w - b - n + 1):
                        with self.subTest(seed=seed, w=w, b=b, n=n, r=r):
                            self.assertEqual(history(x, y, covs, states, increments, band, n, r),
                                             partition(triangles, band, n, r))


# Independent moment evaluation. The nodes at 0, ±1, ±2, ±3 integrate
# all polynomials of degree <= 7 against a one-dimensional standard normal.
# Each conditional product below has degree at most six in the fresh noise.
RULE = ((0, 70), (1, 45), (-1, 45), (2, 9), (-2, 9), (3, 1), (-3, 1))


def divide(n, d):
    if n % d:
        raise ArithmeticError((n, d))
    return n // d


def apply_map(matrix, v):
    return tuple(sum(a * b for a, b in zip(row, v)) for row in matrix)


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def expectation(samples, f):
    d = sum(weight for weight, _ in samples)
    return divide(sum(weight * f(x) for weight, x in samples), d)


def noise(matrix):
    result = []
    for point in product(RULE, repeat=len(matrix[0])):
        weight = 1
        for _, w in point:
            weight *= w
        result.append((weight, apply_map(matrix, tuple(x for x, _ in point))))
    return result


def response(samples):
    # Direct central moments, without matrix traces or Wick contractions.
    means = tuple(expectation(samples, lambda a: a[i]) for i in range(7))

    def cov(i, j):
        return expectation(samples, lambda a: (a[i]-means[i]) * (a[j]-means[j]))

    triple = expectation(samples, lambda a:
                         (a[0]-means[0]) * (a[1]-means[1]) * (a[2]-means[2]))
    return (*means[:3], means[3]+cov(1, 2), means[4]+cov(0, 1), means[5]+cov(0, 2),
            means[6]+cov(0, 3)+cov(1, 5)+cov(2, 4)+triple)


def interpolate(size, evaluate):
    # Store seven even quadratics by polarization on the next frame.
    zero = (0,) * size
    basis = [tuple(int(i == j) for j in range(size)) for i in range(size)]
    origin = evaluate(zero)
    singles = [evaluate(v) for v in basis]
    doubles = {(i, j): evaluate(plus(basis[i], basis[j]))
               for i in range(size) for j in range(i)}

    def state(z):
        terms = []
        for k in range(7):
            total = 0 if k in (3, 6) else origin[k]
            total += sum(t*t*(singles[i][k]-origin[k]) for i, t in enumerate(z))
            total += sum(z[i]*z[j]*(d[k]-singles[i][k]-singles[j][k]+origin[k])
                         for (i, j), d in doubles.items())
            terms.append(total)
        return tuple(terms)

    challenge = tuple((-1)**i * (i+2) for i in range(size))
    values = evaluate(challenge)
    if state(challenge) != tuple(v-origin[k] if k in (3, 6) else v
                                 for k, v in enumerate(values)):
        raise ArithmeticError("Gaussian update failed quadratic interpolation")
    return origin[6], state


class TransportedMoments(unittest.TestCase):
    def test_quadrature(self):
        for power, moment in enumerate((1, 0, 1, 0, 3, 0, 15, 0)):
            self.assertEqual(sum(w * z**power for z, w in RULE), 180*moment)

    def test_rectangular_lifts(self):
        # Each transition has a different coarse space. The microscopic
        # observation map has a null row and the last noise is low rank.
        nonzero = set()
        for seed in (11, 37, 53):
            rng = Random(seed)

            def matrix(d, e):
                return tuple(tuple(rng.randrange(-2, 3) for _ in range(e)) for _ in range(d))

            def sym():
                a = matrix(4, 4)
                return add(a, transpose(a))

            h, x, y = sym(), sym(), sym()
            dims = [4, 3, 2, 3, 2, 2, 1]
            m = len(dims)-1
            low = [matrix(dims[i], dims[i+1]) for i in range(m)]
            high = [matrix(d, 1 if j != 2 else 2) for j, d in enumerate(dims)]
            obs = matrix(3, 4) + ((0, 0, 0, 0),)
            samples = list(map(noise, high))

            def pull(z, i, j):
                for index in reversed(range(i, j)):
                    z = apply_map(low[index], z)
                return z

            def bare(z):
                v = apply_map(obs, z)
                return (*(sum(a*b for a, b in zip(v, apply_map(mat, v)))
                          for mat in (h, x, y)), 0, 0, 0, 0)

            states, increments = [bare], []
            for index in range(m):
                def evaluate(z):
                    base = apply_map(low[index], z)
                    return response([(w, states[index](plus(base, a)))
                                     for w, a in samples[index]])
                inc, state = interpolate(dims[index+1], evaluate)
                increments.append(inc)
                states.append(state)
            increments.append(response([(w, states[m](a)) for w, a in samples[m]])[6])

            # Build the triangle values separately, using the microscopic
            # covariances with physical scaling beta, alpha = beta * R^3.
            beta, R = 5, 6
            alpha = beta * R**3
            covs, parent = [], obs
            for j in range(m+1):
                root = mul(parent, high[j])
                covs.append(scale(beta, mul(root, transpose(root))))
                if j < m:
                    parent = mul(parent, low[j])
            triangles = {(a, c, e): divide(R**6 * 8 * trace(
                            mul(h, covs[c], x, covs[a], y, covs[e])), beta)
                         for a, c, e in product(range(m+1), repeat=3)}
            for j in range(m+1):
                self.assertEqual(alpha**2 * increments[j],
                                 sum(v for labels, v in triangles.items() if max(labels) == j))

            def mixed_cov(i, origin, shift):
                data = []
                for weight, a in samples[i]:
                    z = plus(shift, a)
                    current = states[i](z)
                    old = states[origin](pull(z, origin, i))
                    data.append((weight, (current[1], current[2], old[5], old[4])))
                mx = expectation(data, lambda z: z[0])
                my = expectation(data, lambda z: z[1])
                return (expectation(data, lambda z: (z[0]-mx)*z[2]),
                        expectation(data, lambda z: (z[1]-my)*z[3]))

            memory, mixed, corrections = {}, {}, {}
            for j in range(m):
                for i in range(j+1):
                    memory[j, i] = expectation(samples[j], lambda z: states[i](pull(z, i, j))[6])
                    left, right = mixed_cov(j, i, (0,)*dims[j])
                    self.assertEqual(alpha**2 * left, sum(triangles[j, j, e] for e in range(i)))
                    self.assertEqual(alpha**2 * right, sum(triangles[j, c, j] for c in range(i)))
                    mixed[j, i] = left + right
                    if i == j:
                        continue
                    for origin in range(i+1):
                        base = mixed_cov(i, origin, (0,)*dims[i])

                        shifted = [(wt, mixed_cov(i, origin, pull(z, i, j)))
                                   for wt, z in samples[j]]
                        # With the old HY mark it is the third edge that
                        # precedes origin. With HX it is the second.
                        left = expectation(shifted, lambda z: z[0]) - base[0]
                        right = expectation(shifted, lambda z: z[1]) - base[1]
                        self.assertEqual(alpha**2 * left, sum(
                            triangles[j, i, e] + triangles[i, j, e] for e in range(origin)))
                        self.assertEqual(alpha**2 * right, sum(
                            triangles[j, c, i] + triangles[i, c, j] for c in range(origin)))
                        corrections[j, i, origin] = left + right

            for w in range(1, m):
                for b in range(1, min(w, m-w)+1):
                    band = range(w-b, w+b)
                    for n in range(w-b+1):
                        for r in range(w-b-n+1):
                            parts = [
                                sum(v for j, v in enumerate(increments) if j not in band),
                                sum(memory[j, j-n] for j in band),
                                sum(mixed[j, j-n] for j in band),
                                sum(corrections[j, i, i-r] for j in band for i in range(j-n, j))
                            ]
                            nonzero.update(idx for idx, val in enumerate(parts) if val)
                            with self.subTest(seed=seed, w=w, b=b, n=n, r=r):
                                self.assertEqual([alpha**2*p for p in parts],
                                                 partition(triangles, band, n, r))
        self.assertEqual(nonzero, set(range(4)))


if __name__ == "__main__":
    unittest.main()
