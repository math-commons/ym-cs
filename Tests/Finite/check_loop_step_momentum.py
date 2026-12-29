"""Deterministic normalization checks for the winding spectral laws.

The solvable periodic kernel below is an independent model of the contact
singularity. It provides a discrete spectrum on which to test the factors of
2, pi and the changes of variable in the high-momentum statements.
"""
from math import cos, exp, fsum, gamma, lgamma, pi, sin
from unittest import TestCase, main


def simpson(f, a, b, n):
    h = (b-a) / n
    odd = fsum(f(a+i*h) for i in range(1,n,2))
    even = fsum(f(a+i*h) for i in range(2,n,2))
    return h*(f(a)+f(b)+4*odd+2*even)/3


def transformed(g,u):
    # Direct oscillatory integral. Integrate the tail by parts ten times.
    end = 100*pi
    s = u*u + end*end
    prev,cur = 0,s**(-g)
    tail = 0j
    for j in range(10):
        tail += 1j**(j+1)*cur
        prev,cur = cur,-(2*(g+j)*end*cur + j*(2*g+j-1)*prev)/s
    body = simpson(lambda v: cos(v)*(u*u+v*v)**(-g),0,end,100000)
    return 2*(body+tail.real)


def density(g):
    return 2**(2-2*g)*pi/gamma(g)**2


def mass(g):
    # Integral of (lambda^2 - 1)^(g-1) computed by t=lambda^-2.
    return density(g)*gamma(0.5-g)*gamma(g)/(2*gamma(0.5))


def laplace(g,u):
    # r=(lambda-1)^g gives an ordinary integrand at r=0.
    def atom(r):
        h = r**(1/g)
        return exp(-u*(1+h))*(2+h)**(g-1)/g
    return density(g)*simpson(atom,0,(42/u)**g,2048)


def periodic_mode(n,g,terms):
    # Positive-frequency expansion of
    # exp(-2*pi*g*t) * |1-exp(-2*pi*(t+i*y))|^(-2*g).
    a = [1.0]
    for j in range(n+terms):
        a.append(a[-1]*(g+j)/(j+1))
    for j in range(terms):
        yield (n+2*j+g)/n,a[j]*a[n+j]*(2*pi*n)**(1-2*g)


class Momentum(TestCase):
    def test_zero_time(self):
        for g in (0.006,0.05,0.25,0.45,0.495):
            self.assertAlmostEqual(mass(g)/(2*gamma(1-2*g)*sin(pi*g)),1,places=11)

    def test_positive_time(self):
        for g in (0.1,0.25,1/3):
            for u in (0.4,2,5):
                self.assertAlmostEqual(transformed(g,u),laplace(g,u),places=10)

    def test_periodic_kernel(self):
        for g in (0.1,0.25,0.42):
            # The local coefficient of this periodic kernel is (2*pi)^(-2*g).
            C = (2*pi)**(-2*g)
            for n in (100,2000,20000):
                # Gauss summation gives the total mass of the mode at time zero.
                p = (2*pi*n)**(1-2*g)
                m = p*gamma(1-2*g)*exp(lgamma(n+g)-lgamma(n+1-g))/(gamma(g)*gamma(1-g))
                self.assertLess(abs(m/(C*mass(g))-1),0.03/n**2+2e-10)
            n = 16000
            band = fsum(w for x,w in periodic_mode(n,g,n) if 1.2 < x < 2.8)
            ref = C*density(g)*simpson(lambda x: (x*x-1)**(g-1),1.2,2.8,4096)
            self.assertLess(abs(band/ref-1),3/n)

    def test_energy_marginal(self):
        # Integrating the joint two-gamma law over momenta gives the original
        # one-variable law. The density here is per unit momentum.
        for g in (0.025,0.2,0.48):
            integral = gamma(0.5)*gamma(g)/gamma(0.5+g)
            self.assertAlmostEqual(density(g)*integral/(2*pi),1/gamma(2*g),places=13)


if __name__ == "__main__":
    main()
