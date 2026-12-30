# One square, a quantitative gap and the role of multiplicity

[Signed and operator theorems](../../Lean/Observables/SquarePhysical.lean) · [Clover construction](INFINITE-CLOVERS.md) · [Proof inventory](../BUILD.md)

**25 December 2026.** For a single thermal state the proof now needs just one square at one physical time. The interacting estimate on that square and a lower bound for a nonzero excitation remain open. This note gives the Lean argument and the exact hypothesis needed to handle repeated spectra. The earlier temperature change gives stronger numerical thresholds on paper, under its stated hypotheses. We do not use that calculation here.

If the first $d\ge2$ states can split, use the two-rectangle criterion instead. It yields some positive rate without requiring exact repetition of the spectrum.

With $R=n/3$ and $0<\varepsilon\le1/64$, the [finite signal theorem](FINITE-SIGNAL.md) uses the same two partition functions plus four marked expectations to certify a nonzero excited state.

**Which excitation to test.** At every finite thermal rank, [three real two-point readings suffice](ELEMENTARY-SIGNAL.md). The excited clover sector is nonzero exactly when $C_{22}(2)-C_{22}(4)+C_{01}(2)>0$. Both contributions are nonnegative. Either a strictly positive mixed reading or a strict diagonal decrease will do.

**Improved one-state threshold.** The four-thirds cooling step permits a deficit of $0.101758$ and improves the rates at smaller deficits. The original bounds below remain valid.

## What to estimate

Use time first in the following formulas. Fix the physical length $R>0$ and take the continuum thermal trace with the full signed regulator. Define

$$
 P_R=\frac{Z(2R,2R,2R)}{Z(R,2R,2R)^2}.
$$

The [one-state result](../../Lean/Observables/SquareEndpoint.lean) applies if $P_R\ge 1-\varepsilon$ with $0<\varepsilon\le1/14$. At unit coupling and nonnegative level it gives all the [infinite-volume clover products](INFINITE-CLOVERS.md), a common time flow, a unique invariant line and exponential clustering for arbitrary pairs of reflected words. On the orthogonal complement of the invariant vectors the norm contracts at least as fast as $e^{-Mt}$ for every real $t\ge0$, with

```math
 M=\frac1R\log\!\left(\frac{32}{441\varepsilon}\right).
```

The [excitation test](../../Lean/Observables/InfiniteCloverDetection.lean) still has to succeed for that complement to be nonzero. A scalar trace estimate alone permits a trivial clover sector.

| Upper bound on $1-P_R$ | Lower bound on $MR$ rounded down |
|---|---:|
| $1/14$ | 0.01574 |
| $1/16$ | 0.14927 |
| $1/32$ | 0.84242 |
| $1/100$ | 1.98186 |
| $1/400$ | 3.36815 |

Three ways to supply the estimate are useful.

* **Bare partition functions.** At one spacing, double only the temporal count of a mesh approaching $(R,2R,2R)$ and retain the exact spatial counts. Take the resulting partition function divided by the square of the original. The bulk and reference terms cancel. The [mesh limit](../../Lean/Observables/SquareTest.lean) of this ratio equals $P_R$. It suffices to pass on arbitrarily fine approaching meshes. Equality of the limiting ratio is also allowed in the continuum theorem. The cutoff test at $13/14$ at some $R$ is equivalent to the one-state torus conclusion at some scale.
* **An integrated estimate on the full transfer power.** At the spatial square of side $2R$ use $m$ ticks for time $R$ and exactly $2m$ for the numerator on a calibrated tower. The positive-cut identity and a conditional or integrated Poincaré bound need to give local impurity plus variance at most $\varepsilon$ for arbitrarily late indices. This replaces the earlier sufficient budget $1/2800$ on each of three shapes by $1/14$ on one. Alternatively, a [trial effect](../../Lean/Observables/CutSandwich.lean) of trace at most one missing at most $\varepsilon/2$ of the thermal weight suffices.
* **Two cubes.** The [density inequality](../../Lean/Observables/PairCubes.lean) gives $P_R\ge Z(2R,2R,2R)/Z(R,R,R)^8$. Thus passing the old test at $399/400$ gives $M=\log(12800/441)/R$ on the common clover space. The one-square test may pass at the same scale even if the two-cube bound is inconclusive. Conversely, a passing square forces a strict two-cube inequality at scale $1024R$ by [nine scalar iterations and one further doubling](../../Lean/Observables/SquareCubes.lean). That conversion is only used for the equivalence. The quantitative rate uses $R$ directly.

## Why the estimate propagates

Write $F=\log Z$ and $D(t;x,y)=1-\exp(F(2t,x,y)-2F(t,x,y))$. Each orientation is a positive heat trace, although the underlying path integral can be complex. Only cyclic permutations are needed.

### The cooling and spatial steps

For normalized heat weights $p_i$ the defect is $2\sum_{i<j}p_ip_j$. At twice the time the normalized weights are $p_i^2/\sum_j p_j^2$. Hence

$$
 2D(2t;x,y)(1-D(t;x,y))^2\le D(t;x,y)^2 .
$$

This [bound](../../Lean/Observables/SquareCooling.lean) is sharp for two nonzero weights. In Lean the second exterior coefficient controls the sum over pairs, including an infinite summable list.

Set $x_0=D(t;2t,2t)$ and $W(x)=2x-x^2/2$. If a transverse side $2t$ is doubled, the new numerator is a fourth-time trace on the old shape by cyclicity. The new denominator is at most the fourth power of the original short-time trace. The preceding inequality gives

$$
 1-\frac{Z(4t,x,y)}{Z(t,x,y)^4}
 \le 1-(1-D(t;x,y))^2+\tfrac12 D(t;x,y)^2=W(D(t;x,y)).
$$

[Widen](../../Lean/Observables/SquareStretch.lean) first to $(2t,4t)$, then to $(4t,4t)$. The defect $y$ there at time $t$ is at most $W(W(x_0))$. On $0\le x_0\le1/14$ the [polynomial bounds](../../Lean/Observables/SquareIteration.lean) give $y/(1-y)\le21x_0/4$. Now double time. For $x_1=D(2t;4t,4t)$,

$$
 x_1\le \frac{441}{32}x_0^2 .
$$

The product of $441/32$ with $1/14$ equals $63/64<1$. [Iteration](../../Lean/Observables/SquareRate.lean) gives $D(t;2t,2t)\le(32/441)e^{-Mt}$ at every $t=2^nR$.

### All aspect ratios and real times

For $s=2t$, [cool the three intermediate shapes](../../Lean/Observables/SquareWindow.lean) to time $s$. Summing their log deficits with weights $4,2,1$ gives

$$
  8F(s,s,s)-F(2s,2s,2s)\le 5e^{-Ms}.
$$

Monotonicity of $F/(txy)$ in each side bounds every $D(s;x,y)$ on $[s,2s]^2$ by this deficit. To reach $[s,2^{j+1}s]^2$ the earlier spatial comparison costs a factor $9^j$. For each fixed aspect ratio and any $0<\mu<M$, [absorb that constant](../../Lean/Observables/SquareCover.lean) at sufficiently large $s$. Given a real lower length $L$, choose $s\le L<2s$. All transverse periods in $[L,KL]$ then have tail relative to the top at most $e^{-\mu s}/162$ and energy exclusion at least $\mu$ at that shape.

[Continuing each tail weight](../../Lean/Observables/SquareHeat.lean) through the remaining time $t-s$ gains $e^{-\mu(t-s)}$. This step avoids losing a factor two in the rate on passing to real lengths. For every $t\ge L$ the log deficit is at most $2 e^{-\mu L}$.

### Pressure and the endpoint

For $t,x,y\in[L,KL]$, apply the last estimate in three successive orientations, allowing aspect bound $2K$. With $B=(t,x,y)$ and $V=txy$ this gives $8F(B)-F(2B)\le14e^{-\mu L}$. Fix $b=e^{-\mu L}$. The adjusted density $(F(B)-2b)/V$ [increases under doubling](../../Lean/Observables/SquareBulk.lean) with this same $b$ for every later step. The unadjusted density is decreasing under enlargement in each argument. Every fixed positive box fits inside a sufficiently large double of $B$. Thus the infimum $z$ of the density over all positive boxes is finite, and

$$
             0\le F(B)-zV\le 2e^{-\mu L}.
$$

This proves [the required scalar estimate](../../Lean/Observables/SquarePrice.lean) for every $\mu<M$ with the same $z$. In [the clover difference inequalities](../../Lean/Observables/SquareEndpoint.lean) take $\mu$ up to $M$ at fixed word and fixed integer time. Continuity keeps $M$ itself for the common gap and clustering.

## A repeated thermal spectrum

Suppose every continuum heat list has constant blocks of $d$ consecutive weights, $d\ge1$, on **every** positive real transverse rectangle. This includes finite lists padded by zeros. [Taking one weight per block](../../Lean/Observables/SquareFactor.lean) gives the cyclic heat trace $Z/d$. The input on the full square is now $dP_R\ge1-\varepsilon$. A sufficient operator test is thermal population outside the first $d$ states at most $\varepsilon/2$ on the same calibrated square. Indeed if the missed fraction is $\delta$, then [Cauchy–Schwarz](../../Lean/Observables/SquareFraction.lean) gives $dP_R\ge(1-\delta)^2$. The grouped cut test can use up to $d$ classes with unrelated preferred directions.

[Restoring the full trace](../../Lean/Observables/SquareRank.lean) gives thermal multiplicity $d$, a clover gap at the same $M$, and between one and $d^2$ invariant clover directions. For a proposed exact pairing at level one, this asks for $P_R\ge13/28$, or full inverse purity at most $28/13$. The pairing proposal requires independent work. Degeneracy of just the ground state at one size does not imply the block hypothesis. For $d>1$ this result uses no symmetry of the clover insertions, and leaves uniqueness of the local vacuum open.
