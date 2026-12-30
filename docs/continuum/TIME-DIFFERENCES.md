# Derivatives of the signed log partition function

[Original lattice statement](../../Lean/Observables/TimeSigned.lean) · [Higher differences](../../Lean/Observables/TimeHigher.lean) · [Secant estimate](../../Lean/Observables/TimeSecant.lean) · [Marked correlations](CLOVER-RESPONSE.md)

## What survives removal of the cutoff

Work at unit coupling and reference length one with any integer level $k$. Write $f(T)=P(X,Y,T)$ for the continuum reference-subtracted log partition function, at positive spatial lengths $X,Y$. Keep the two spatial counts $b,c$ and the spacing $a$ fixed throughout a single difference calculation. Put

$$
 B(m)=\log\mathrm{Re}\ Z_a(m,b,c),\qquad
 D_a B(m)=\frac{B(m)-B(m+1)}a .
$$

The signed partition value is real and strictly positive. The determinant phase is retained. Theorem [Time.actual](../../Lean/Observables/TimeSigned.lean) gives, for **each fixed integer $j\ge2$**,

```math
      D_a^j B(m) \longrightarrow (-1)^j f^{(j)}(T)
      \quad\text{if}\quad
      a\to0,\quad (am,ab,ac)\to(T,X,Y)\in(0,\infty)^3 .
```

The quantifiers allow arbitrary filters and moving counts, including odd counts. The limit requires neither an estimate on the number of low levels nor a nonzero lower bound on an excitation. The [fixed-torus construction](FIXED-TORUS.md) and the positive transfer data suffice.

For instance the second derivative is the limit of

```math
 \frac{\log Z_m-2\log Z_{m+1}+\log Z_{m+2}}{a^2}.
```

The bulk price is linear in the time count at fixed spatial counts. Every stencil above cancels it exactly. The first derivative of the **bare** log generally retains the price. This theorem makes no convergence claim for that first difference. The adjacent-count rank test uses a different combination in which the same linear term cancels.

## Why the small denominator is controlled

The bare lattice errors at neighboring lengths need not be $o(a^j)$ separately. The argument uses the shape of the entire sequence of positive transfer powers.

**1.** Start with the log after the usual volume subtraction. At each mesh take a count $N$ tracking physical time one. Subtract $mB(N)/N$ from the log, writing $H$ for the result. This second subtraction gives the same $H$ if one starts with the bare log. The [normalized trace](../../Lean/Observables/TimeMonotone.lean) $F(m)=e^{H(m)}$ is a sum of nonnegative multiples of $\lambda^m$ with $0\le\lambda\le1$ for $m\ge2$. The normalization $F(N)=1$ bounds each base.

**2.** $D_a$ multiplies each power by $(1-\lambda)/a$. All iterated differences remain in the same class. A [secant sandwich](../../Lean/Observables/TimeSecant.lean) controls the one-step derivative between secants over fixed physical distances. Pass to the moving limit first, then shrink the distance. Iteration gives [all orders for the positive trace](../../Lean/Observables/TimeRegular.lean). Smoothness of the continuum log follows from the convergent heat series on positive times.

**3.** For a scalar sequence $H$ define $U_j=\exp(a^jD_a^jH)$ and $V_j=(U_j-1)/a^j$. The [exact identities](../../Lean/Observables/TimeRatio.lean) are

```math
   U_{j+1}(m)=U_j(m)/U_j(m+1),\qquad
   V_{j+1}(m)=D_a V_j(m)/U_j(m+1).
```

At the first step $V_1=D_a F/F(\cdot+1)$. The [product rule](../../Lean/Observables/TimeJetRules.lean) and [inverse rule](../../Lean/Observables/TimeJetField.lean) propagate convergence of differences through these identities. For $j\ge1$ the shifted denominators tend to one. Finally [unpacking the logarithm](../../Lean/Observables/TimeLogarithm.lean) uses the derivative of log at one, including the case $V_j=0$.

**4.** The anchored continuum log is $f(T)-Tf(1)$. The [two linear subtractions](../../Lean/Observables/TimeSubtract.lean) disappear for every $j\ge2$ on both sides. This proves the statement directly for the original lattice values.

## Scope

This is a derivative in the circumference of the time circle at fixed spatial periods. It supplies no ultraviolet estimate at a collision and no large-volume gap bound. The [clover result](CLOVER-RESPONSE.md) uses a reflected comparison to control complex marked readings, for which the nonnegative power expansion alone would be insufficient.
