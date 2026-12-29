"""Finite tests for the arbitrary-moment and operator arguments in §§13–17.

These check exact finite matrix identities and combinatorial steps. The
thermal example has a nontrivial zero eigenspace and complex insertions.
"""
from itertools import combinations, product
from math import exp, factorial, log, sqrt
from random import Random
from unittest import TestCase, main

from check_loop_step_contact import T, I2, add, mul, adj, tr, eye, kron, scale


def norm(A):
    return sqrt(sum(abs(x)**2 for row in A for x in row))


def sub(A,B):
    return add(A,scale(-1,B))


def comm(X,Y):
    return sub(mul(X,Y),mul(Y,X))


def tensor(*terms):
    m = [[1]]
    for t in terms:
        m = kron(m,t)
    return m


def generators(m,indices):
    return [add(*(tensor(*(t if a == b else I2 for b in range(m)))
                  for a in indices)) for t in T]


def casimir(J):
    return scale(0.5,add(*(mul(x,x) for x in J)))


def diagonal(vals):
    return [[x if i == j else 0 for j in range(len(vals))]
            for i,x in enumerate(vals)]


N = 42
lam = (1.0,0.98,0.91,0.0)
W = [[0.8,0.1j,0.3,0.4j],[-0.1j,-0.4,0.7+0.1j,0.3],
     [0.3,0.7-0.1j,0.2,-0.4j],[-0.4j,0.3,0.4j,0.2]]
Z = sum(x**N for x in lam)


def power(q):
    assert q>=0
    return diagonal([x**q for x in lam])


def word(times,turn=N):
    V = eye(len(lam))
    last = 0
    for t in times:
        V = mul(V,power(t-last),W)
        last = t
    return mul(V,power(turn-last))


def half(times):
    return scale(1/sqrt(Z),word(times,N//2))


def shift(A,s):
    return [[A[i][j]*(a/b)**s if a>0 and b>0 else 0
             for j,b in enumerate(lam)] for i,a in enumerate(lam)]


def pulse(P,a):
    return half([a]+[t+a for t in P])


class HistoryTests(TestCase):
    def test_nested(self):
        labels = [0,1,2,3]
        all4 = generators(4,labels)
        left = generators(4,[0,1])
        right = generators(4,[2,3])
        cross = generators(4,[1,2])
        P = casimir(left)
        self.assertEqual(norm(mul(P,add(P,scale(4,eye(16))))),0)
        for J in (all4,left,right):
            for x in J:
                self.assertEqual(norm(comm(x,P)),0)
        # A crossing group would invalidate the ordered cancellation.
        self.assertGreater(norm(comm(casimir(cross),P)),1)
        # Activate the coarse group through arbitrary future factors of
        # either child, with signed exponents on their own intervals.
        Q = casimir(right)
        V = mul(add(eye(16),scale((1-exp(.13))/4,P)),
                add(eye(16),scale((1-exp(-1.1))/4,Q)))
        self.assertLess(norm(sub(add(*(mul(x,V,x) for x in all4)),
                                scale(2,mul(casimir(all4),V)))),1e-12)

    def test_history(self):
        self.assertEqual(W,adj(W))
        for P,Q in [([2],[6,12]),([3,5,12],[4,10]),([],[1,4]),([5,9],[1,10,12])]:
            A,B = half(P),half(Q)
            self.assertAlmostEqual(tr(mul(adj(A),B)),
                                    tr(word(Q+[N-t for t in reversed(P)]))/Z)
            for s in (-1,0,2):
                self.assertLess(norm(sub(shift(A,s),half([t+s for t in P]))),1e-13)
            R = [N//2-t for t in reversed(P)]
            self.assertLess(norm(sub(adj(A),half(R))),1e-13)
            for s in (-1,1):
                self.assertLess(norm(sub(adj(shift(A,s)),shift(adj(A),-s))),1e-13)
            # The positive displacement projects out zero-eigenvalue rows.
            b = shift(pulse(P,1),-1)
            self.assertEqual(norm([b[-1]]),0)
            self.assertLess(norm(sub(b,shift(pulse(P,3),-3))),1e-13)
            self.assertAlmostEqual(tr(mul(adj(B),b)),tr(mul(adj(B),W,A)))
            self.assertAlmostEqual(tr(mul(adj(B),b)),tr(mul(adj(shift(B,-1)),pulse(P,1))))

    def test_positive_moment(self):
        histories = [[],[3],[6,8],[5,7,11],[4,9,17,18]]
        rng = Random(47)
        for _ in range(12):
            c = [complex(rng.uniform(-1,1),rng.uniform(-1,1)) for _ in histories]
            v = add(*(scale(x,half(H)) for x,H in zip(c,histories)))
            direct = sum(c[i].conjugate()*c[j]*tr(word(Q+[N-t for t in reversed(P)]))/Z
                         for i,P in enumerate(histories) for j,Q in enumerate(histories))
            self.assertAlmostEqual(direct,norm(v)**2)

    def test_semicircle(self):
        # Work on an eightfold subdivision so that cuts are strictly
        # between neighboring points and the perturbation is exact.
        n = 8*12
        def active(times,cut):
            return {i for i,t in enumerate(times) if 0 < (t-cut)%n < n//2}
        for tup in combinations(range(0,n,8),5):
            shift_set = active(tup,4)
            moved = [(t+(2 if i in shift_set else 0))%n for i,t in enumerate(tup)]
            for i,t in enumerate(moved):
                below = active(moved,t-1)
                above = active(moved,t+1)
                self.assertEqual(below-above,{i})
                self.assertTrue(above <= below)

    def test_marked_slot(self):
        rng = Random(92)
        for D,m in product((2,4), (2,8,18)):
            A,delta = exp(m/2),0.09
            eps = 1/(1+A)
            eta = delta*min(eps,1/(8**D*factorial(D)))
            for _ in range(150):
                t = rng.random()*eta
                rem = D
                lhs,rhs,X = 0.,0.,1.
                for _ in range(m):
                    p = rng.randint(1,4)
                    j = rng.randint(0,min(p,rem))
                    rem -= j
                    marked = rng.choice((True,False))
                    r = 0 if marked else rng.choice((0,2))
                    y = min(exp(rng.uniform(0,6)),delta/t)
                    X = max(X,y)
                    lhs += j*log(eta/t)+p*log(t*y)+r*log(y)
                    rhs += p*log(delta)+2*log(y)+(log(eps) if marked else 0.)
                self.assertLessEqual(lhs,rhs+X**2/8+1e-10)


if __name__ == '__main__':
    main()
