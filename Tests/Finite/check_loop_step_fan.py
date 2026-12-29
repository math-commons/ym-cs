"""Finite shape, overlap and Hankel checks for WILSON-STEP.md (46)-(72)."""
from collections import defaultdict
from itertools import product
from math import exp, fsum, log
from random import Random
from unittest import TestCase
import unittest


def scales(b):
    assert b >= 4 and b & (b-1) == 0
    return [2**j for j in range(1, b.bit_length()-1)]


def height(y, r, b):
    return 2*int(r*y/b)


def sites(r):
    return range(r, 2*r, 2)


def paths(s, b):
    bars = [sites(r) for r in scales(b)]
    for y in range(-b,b+1,2):
        ys = [height(y,r,b) for r in scales(b)]
        for left in product(*bars):
            for right in product(*bars):
                # The right changes occur at s-X_r, descending the heights.
                corners = [(0,0)]
                for x,z in zip(left,ys):
                    corners.extend(((x,corners[-1][1]),(x,z)))
                for x,z in zip(reversed(right),reversed([0,*ys[:-1]])):
                    corners.extend(((s-x,corners[-1][1]),(s-x,z)))
                corners.append((s,0))
                edges = []
                for (x,u),(z,v) in zip(corners,corners[1:]):
                    assert x<=z
                    if x==z:
                        edges.extend((1,x,k) for k in range(min(u,v),max(u,v)))
                    else:
                        assert u==v
                        edges.extend((0,k,u) for k in range(x,z))
                assert len(edges)==len(set(edges))==s+2*abs(y)
                yield edges


def exact_occupancy(s,b):
    count = defaultdict(int)
    n = 0
    for edges in paths(s,b):
        n += 1
        for e in edges:
            count[e] += 1
    return {e:c/n for e,c in count.items()}


def occupancy(s,b):
    total = defaultdict(float)

    def before(r,i):
        # P(X_r<=i)
        return max(0, min(1, ((i-r)//2+1)/(r//2)))

    for y in range(-b,b+1,2):
        prev = 0
        for r in scales(b):
            h = height(y,r,b)
            for x in sites(r):
                for v in range(min(h,prev),max(h,prev)):
                    for xx in (x,s-x):
                        total[1,xx,v] += 1/(b+1)/(r//2)
            for i in range(0 if r==2 else r//2,2*r):
                p = (1 if r==2 else before(r//2,i)) * (1-before(r,i))
                if p:
                    for xx in (i,s-1-i):
                        total[0,xx,prev] += p/(b+1)
            prev = h
        assert prev==y
        for i in range(b//2,s-b//2):
            p = before(b//2,i)*before(b//2,s-1-i)
            if p:
                total[0,i,y]+=p/(b+1)
    return total


class FanTests(TestCase):
    def test_exact(self):
        for b in [4,8,16]:
            e, f = exact_occupancy(16*b,b), occupancy(16*b,b)
            self.assertEqual(e.keys(),f.keys())
            self.assertLess(max(abs(f[k]-x) for k,x in e.items()),1.e-13)

    def test_rates(self):
        for b in [4,8,16,32,64,128]:
            s = 16*b
            p = occupancy(s,b)
            self.assertLessEqual(max(p.values()),1+1.e-13)
            self.assertGreater(min(p.values()),0)
            mean = s + 2*fsum(abs(y) for y in range(-b,b+1,2))/(b+1)
            self.assertAlmostEqual(fsum(p.values()),mean,9)
            self.assertLess(fsum(a*a for a in p.values()),12*(s/b+log(b)))

    def test_offset(self):
        for b in [4,8,16,32,64,128]:
            offsets = range(-b,b+1,2)
            n = len(offsets)
            for cutoff in offsets:
                x = sum(abs(v)<=cutoff for v in offsets)
                y = sum(abs(v-w)<=cutoff for v in offsets for w in offsets)
                self.assertLessEqual(y,n*x)

    def test_discount(self):
        for n in [2,8,32,128,512]:
            for beta in [16.,512.]:
                for a in [.05,.5,1.]:
                    self.assertLessEqual((1+a/beta)**n-1,
                                         a*exp(a*n/beta)*n/beta)


class BandTests(TestCase):
    def test_telescoping(self):
        # Exact rational data after multiplying through by a common denominator.
        r = Random(177)
        for m in [1,2,4,8,16,32,64]:
            d = [r.randrange(-200,200) for _ in range(2*m+1)]
            f = [1-v for v in d]
            mixed = sum(f[j]-f[j+1] for j in range(m))
            energy = sum(f[j+i]-f[j+i+1] for j in range(m) for i in range(m))
            self.assertEqual(mixed,d[m]-d[0])
            self.assertEqual(energy,sum(d[j+m]-d[j] for j in range(m)))

    def test_band_energy(self):
        r = Random(93)
        for _ in range(60):
            n = 1024
            rates = [2**r.uniform(-12,4) for _ in range(6)]
            weights = [r.random() for _ in rates]
            def d(v):
                return 1-fsum(w*(exp(-p*v)+exp(-p*(n-v)))/(1+exp(-p*n))
                              for w,p in zip(weights,rates))/fsum(weights)
            values = [d(v) for v in range(n+1)]
            u = 0.
            for i in range(10):
                m = 2**i
                u = max(u,values[m]-values[m//2])
                energy = fsum(values[j+m]-values[j] for j in range(m))
                self.assertLessEqual(energy,4*m*u+1.e-12)

    def test_sharp_cancellation(self):
        r = Random(94)
        for _ in range(500):
            # Polarized even Gram relation (69), with arbitrary delayed data.
            a,b,c,d = [r.gauss(0,1) for _ in range(4)]
            x,y = [r.gauss(0,1) for _ in range(2)]
            diff = (a-c,b-d)
            lag = a*diff[0]+b*diff[1]
            double = 2*lag-diff[0]**2-diff[1]**2
            mixed = x*diff[0]+y*diff[1]
            budget = (a-x)**2+(b-y)**2
            self.assertAlmostEqual(budget+2*mixed-double,
                                   (c-x)**2+(d-y)**2,12)


if __name__=="__main__":
    unittest.main()
