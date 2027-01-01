# Osterwalder–Schrader axioms for the six curvature fields

**The full Osterwalder–Schrader (OS) axioms on $\mathbb R^3$ remain open in this construction at every level, including pure Yang–Mills ($k=0$).** We prove reflection positivity on fixed rectangular three-tori at every integer level. For $g_3^2=R=1$ and integer $k\ge 0$, we reconstruct a Hilbert space with Euclidean time evolution at fixed spatial volume.

The observables here are the six reference-subtracted clover fields $Q_{ij}$ corresponding to $\mathrm{tr}(B_i B_j)$, with $0\le i\le j\le 2$. A separated product has distinct insertion points modulo the periods. Equal times are allowed if the spatial positions differ. This reconstruction covers only the six fields and their products. The [Wilson loop results](../REPORT.md#2-wilson-squares-on-a-fixed-cube) are separate.

## Status by axiom

We use the numbering of Osterwalder and Schrader, [Part I, §3](https://doi.org/10.1007/BF01645738), and include the sufficient growth condition for reconstruction from [Part II, §IV.1](https://doi.org/10.1007/BF01608978).

The OS axioms concern Schwinger distributions acting on test functions. The distinction matters near collisions. Even for test functions that vanish to all orders there, continuity at separated points gives no control over how fast a correlation can grow as the points approach each other.

In the table, the fixed-torus E0 and E2 results hold for any $g_3^2,R>0$ and integer $k$. The cited E1 and E3 identities and the entire infinite-volume column use $g_3^2=R=1$ and integer $k\ge 0$. The definition of `plane` uses `limUnder`. Identities for this candidate become statements about infinite-volume correlations once [convergence](../Lean/Observables/InfiniteCloverTheory.lean#L48-L63) is proved, here under [`ThermalBound.Scalar`](#what-would-give-infinite-volume-correlations).

| Condition | Fixed torus, unconditional | $\mathbb R^3$ under `ThermalBound.Scalar` | Still needed for full OS reconstruction |
| --- | --- | --- | --- |
| E0 · Regularity | [Continuity and compact uniform convergence](../Lean/Observables/FixedTorusFields.lean#L24-L37) away from collisions. | [Continuity](../Lean/Observables/MovingPlane.lean#L45) at separated points. | Tempered distribution bounds near collisions and at infinity. |
| E0′ · Linear growth | Each finite number of fields separately. | Convergence for each separated product separately. | Seminorm order at most linear in the number of fields, with constants of at most factorial growth. |
| E1 · Euclidean covariance | [Translations](../Lean/Observables/BoxTranslations.lean#L48). | [Translations](../Lean/Observables/BoxTranslations.lean#L83) and [cyclic rotations](../Lean/Observables/ElementarySymmetry.lean#L70). | All proper rotations, acting on both field indices. |
| E2 · Reflection positivity | [`correlation_os`](../Lean/Observables/FixedTorusOS.lean#L10-L12) for separated products. | [Positive Gram matrices](../Lean/Observables/BoxPositiveLimit.lean#L81) for separated positive-time products. | Positivity on the full OS test space of positive-time insertions. |
| E3 · Permutation symmetry | [Reordering labeled insertions](../Lean/Observables/ElementarySymmetry.lean#L42-L54). | [The same symmetry](../Lean/Observables/ElementarySymmetry.lean#L55-L62) for separated products. | Extend the identity to the Schwinger distributions. |
| E4 · Clustering | Separation is bounded on a torus. | [Exponential factorization](../Lean/Observables/InfiniteCloverCluster.lean#L70) for reflected products at rank one. | Vacuum clustering for smeared fields, including control of any stationary contribution. |

## What `OS` means in Lean

Take any $g_3^2>0$, reference length $R>0$ and integer $k$. Let $A=\sum_a c_a W_a$, where each $W_a$ is a separated product supported in the open half-period $`0<t<T/2`$. The antilinear reflection $\Theta$ conjugates the coefficients, sends $t$ to $-t$ and contributes [one minus sign per time index](../Lean/Continuum/CloverParity.lean#L19). With axis 2 as time, $Q_{02}$ and $Q_{12}$ are odd and the other four fields are even. The assertion is

```math
\langle A\,\Theta A\rangle
=\sum_{a,b} c_a\overline{c_b}\,\langle W_a\,\Theta W_b\rangle \ge 0 .
```

The Lean predicate `LinkRP.OS` denotes this E2 inequality alone. The [finite-lattice inequality](../Lean/Continuum/CloverGram.lean#L29-L36) follows by [gluing a half-history to its adjoint](INTRODUCTION.md#two-uses-of-positivity), even though the link weight is complex. The named corollary [`correlation_os`](../Lean/Observables/FixedTorusOS.lean#L10-L12) applies this to the constructed fields. The [fixed-torus correlation theorem](../Lean/Observables/FixedTorusFields.lean#L24) supplies the convergence hypothesis of [`separated_os`](../Lean/Continuum/CloverContinuum.lean#L62), so the inequality survives the continuum limit at every integer level. The [separate parity theorem](../Lean/Matching/ContinuumParity.lean) proves that the mixed $00,01$ correlation is nonzero at levels $\pm1$ on sufficiently small fixed cubes along the stated sequence of separations.

## What reconstruction gives at fixed spatial volume

From here on take $g_3^2=R=1$ and integer $k\ge 0$. Keep $X,Y>0$ fixed and send the time period to infinity. On the [infinite cylinder](continuum/CYLINDER.md), quotienting by the null vectors of the [positive form](../Lean/Observables/CylinderPositive.lean#L53) and completing gives a [Hilbert space](../Lean/Observables/CylinderTheory.lean#L33-L52). The empty product gives an invariant unit vector. Forward time translations act by a strongly continuous semigroup of symmetric contractions.

The [stationary subspace](../Lean/Observables/CylRankVacuum.lean#L72) is finite dimensional. On its orthogonal complement the semigroup [decays exponentially](../Lean/Observables/MarkedCylinder.lean#L56) at a positive rate that can depend on $X,Y$. The rate could tend to zero as the spatial periods grow. The orthogonal complement could itself be zero.

## What would give infinite-volume correlations

The [bulk pressure theorem](continuum/BULK-PRESSURE.md) gives the limit $p$ of the continuum log partition function $F(T,X,Y)$ divided by the volume $TXY$. This limit cannot detect a constant term such as $\log d$ in $F$. One sufficient route, [`ThermalBound.Scalar`](../Lean/Continuum/YMCSVolume.lean#L1013), controls that term as well. It asks for a positive integer $d$ bounded by a fixed rank ceiling and $\alpha>0$ such that

```math
\exp(F(T,X,Y)-pTXY)=d+O(e^{-\alpha L})
\qquad (T,X,Y\in[L,KL])
```

as $L$ grows for every fixed aspect bound $K\ge 1$, with the [specified error bound](../REPORT.md#3-infinite-volume-clovers-and-the-mass-gap). The construction leaves this estimate open at every nonnegative integer level, including pure Yang–Mills.

Under that hypothesis, Lean proves [convergence of separated correlations and Hilbert space reconstruction](../Lean/Observables/InfiniteCloverTheory.lean#L48-L63) on $\mathbb R^3$, including [reflection positivity](../Lean/Observables/BoxPositiveLimit.lean#L81).

At large time separation, the reflected correlation approaches the matrix element of the [projection onto all stationary states](../Lean/Observables/HorizonConstant.lean#L76). When $d=1$, the vacuum is unique up to scalars and this gives the product of expectations. For $d>1$, the [stationary clover space](continuum/SECTORS.md) may still be one-dimensional. If a topological degeneracy is invisible to local fields, one expects the same factorization. Rank one is a sufficient hypothesis for the proof. At higher rank we must check whether these fields distinguish stationary states, which could leave a residual connected correlation.

Even with that estimate, the distributional bounds and full rotation covariance would still need proofs before one could invoke OS reconstruction of a relativistic theory. A [nonzero excitation](continuum/ELEMENTARY-SIGNAL.md) and a nontrivial mass gap are further physical questions beyond the OS axioms.
