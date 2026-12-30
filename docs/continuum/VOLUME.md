# What one rectangle tells us about the time spectrum

**Conditional result.** The [scalar trace condition](../../Lean/Continuum/YMCSVolume.lean#L1013) suffices for the three diagonal clovers to have limiting time correlations along the specified cubes. A single positive number $\mu$ excludes energies in $(0,\mu)$ from all three spectra. The [slab argument](INFINITE-CLOVERS.md) supplies the rectangle bound. The [common gap](../../Lean/Observables/InfiniteCloverGap.lean) also follows conditionally. The scalar estimate and a surviving excitation remain open.

[Lean proof](../../Lean/Continuum/YMCSVolume.lean) · [Verification](../BUILD.md)

At any fixed spatial periods the [cylinder theorem](CYLINDER.md) removes the time period and proves a common gap bound for the clover products. It allows the rate to depend on the base and uses no large-area assumption.

## The scalar hypothesis and two proved inputs

Work at unit coupling and nonnegative integer level. Use $Q^\circ_{ii}=(Y_{ii}-\langle Y_{ii}\rangle_L)/a^3$ on each torus. Take the continuum limit on each box **before** sending its sides to infinity.

1. **Fixed tori, proved.** [`centered_products`](../../Lean/Observables/FixedTorusTests.lean) gives separated pairs and four-point functions of each diagonal label with moving points and periods, through the [fixed-torus construction](FIXED-TORUS.md).
2. **Partition function.** The [scalar trace condition](../../Lean/Continuum/YMCSVolume.lean#L1013) asks for a bulk subtraction, a positive integer $d\le r$ and a rate $\mu>0$. For each fixed aspect-ratio bound the [adjusted scalar trace](../../Lean/Continuum/RankRate.lean#L17) must approach $d$ exponentially in the shortest length. The [five-box tests](../../Lean/Continuum/YMCSVolume.lean#L1054) give sufficient quantitative inequalities at a single scale. Convergence at each fixed box alone gives no such rate.
3. **Rectangle growth, proved under item 2.** Use periods $2a/3,2b/3,2c/3$ with integer $a,b,c$ between $n$ and $5n$ (here these indices count lengths). Place four copies of one diagonal field at the corners of a rectangle of width $1/3$ in direction 0 or 1 and height $2/3$ in direction 2. The [growth test](../../Lean/Continuum/YMCSVolume.lean#L5783) requires the absolute real part of this four-point function to be at most $C_\delta\exp(\delta n)$ eventually for every $\delta>0$, uniformly over those boxes, directions and labels. Polynomial growth suffices. [Polynomial control](../../Lean/Observables/SlabPadSeed.lean) and the [face comparison](../../Lean/Observables/SlabPadFace.lean) yield [the test](../../Lean/Observables/SlabPadTest.lean) with no further field hypothesis.

## Conclusion and a test for an excitation

Take cubes of side $L_n=2(n+6)$. Let $B_n(j)$ be the real part of the centered pair at time separation $1/3+j$. Set $M=\lfloor n/2\rfloor$ and

$$
C_n(j)=B_n(j)-2B_n(j+1)+B_n(j+2).
$$

[`Padding.spectral`](../../Lean/Observables/SlabPadGap.lean) now gives the conclusions of the [rectangle criterion](../../Lean/Continuum/YMCSVolume.lean#L5845) from the scalar condition alone.

- The **whole sequence** gives a positive spectral representation of each time correlation for moving separations tending to any real $t>1/3$. The three time laws share an interval $(0,\mu)$ free of spectral weight.
- The weight at energy zero is $\lim_n B_n(M)$. For [scalar rank one](../../Lean/Continuum/YMCSVolume.lean#L5851) this weight vanishes.
- In each associated time model an [excitation survives](../../Lean/Continuum/YMCSVolume.lean#L3678) exactly when $\lim_n C_n(2)>0$. A constant contribution drops out of this second difference.

The theorem concerns these observables and this exhaustion by cubes. It does not establish uniqueness for arbitrary growing volumes or exclude lighter states seen by other observables. For that step see the [joint spectral criterion](../../Lean/Continuum/YMCSCollection.lean#L23918).

## Why the hypotheses suffice

**First control the late second difference.** Use a transfer step of length $1/9$ at a common cross-section. Write $R_k$ for the scalar trace over $k$ steps and $m=9M$. The [comparison](../../Lean/Continuum/YMCSVolume.lean#L499) with the shorter box of lengths $L_n,L_n,L_n-2M-2$ contains the factor

$$
2(R_m R_{m+18}-R_{m+9}^2)
=\sum_{i,j}\lambda_i^m\lambda_j^m(\lambda_i^9-\lambda_j^9)^2
$$

in a finite transfer approximation with eigenvalues $\lambda_i$. Equal eigenvalues contribute zero, so diagonal terms affected by centering drop out. Total powers match, which lets us remove the bulk factor. Given a [bounded short pair](../../Lean/Continuum/YMCSVolume.lean#L936) at separation $1/3$ in the shorter box, the scalar condition gives an [exponential bound](../../Lean/Continuum/YMCSVolume.lean#L947) on $C_n(M)$. This yields [subsequential time laws](../../Lean/Continuum/YMCSVolume.lean#L2307) with the common exclusion interval. In the one-state case an exact [weighted variance identity](../../Lean/Continuum/YMCSVolume.lean#L1308) also controls the diagonal terms.

**Then compare boxes.** Changing a transverse period costs a scalar trace defect times a reflected norm of a product of two fields. Reflection positivity and a rotation of axes bound the longer rectangles by [one short rectangle](../../Lean/Continuum/YMCSVolume.lean#L5398). The scalar defect decays exponentially, so the subexponential growth assumption leaves a summable error. Positivity gives a one-sided estimate for changes of the time period. These [period comparisons](../../Lean/Continuum/YMCSVolume.lean#L4579) supply the short-pair bound and convergence of fixed readings. The [combined argument](../../Lean/Continuum/YMCSVolume.lean#L4596) then passes from subsequences to the entire sequence, including its zero-energy weight.
