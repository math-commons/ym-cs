# Infinite volume and common time evolution for the six clovers

The current proof map separates the two remaining interacting estimates. See [thermal entropy](ENTROPY.md) for the scalar input and sector selection for the dependence of the clover gap on the vacuum law.

[Construction](../../Lean/Observables/InfiniteCloverTheory.lean#L56) · [Gap](../../Lean/Observables/InfiniteCloverGap.lean) · [Vacuum](../../Lean/Observables/InfiniteCloverVacuum.lean) · [Fixed torus](FIXED-TORUS.md) · [Time spectra of individual clovers](VOLUME.md) · [Verification](../BUILD.md)

**Conditional theorem, 25 December 2026.** One quantitative scalar trace bound gives the infinite-volume correlations, a common time evolution, a gap at the trace exponent and an invariant space of [dimension](FOUR-STRIPS.md) between one and $d$. At $d=1$ the vacuum is unique up to a scalar and reflected correlations cluster exponentially. Proving the trace bound and detecting a nonzero excitation remain open.

**One new partition function per scale.** The successive volume test characterizes finite thermal rank using boxes of sides $(12\cdot6^n R,3^n R,3^n R)$. Any finite upper bound on $(54\log Z_n-\log Z_{n+1})/53$ at all large sizes, on arbitrarily fine common cutoffs, suffices. The limit after cutoff removal gives $\log d$. An equivalent criterion uses only ground energies on consecutive spatial squares.

The [one-square criterion](SQUARE.md) gives an explicit physical rate. The integrated cut criteria reduce the scalar input to checks on positive transfer powers. The [one-state test](../../Lean/Observables/CutActual.lean) and [higher-rank test](../../Lean/Observables/CutActualGrid.lean) both lead to the construction on this page.

The combined comparison for a split band of rank $d\ge2$ uses one initial upper bound and one lower bound per doubling. The three partition functions at each doubling can all use square spatial bases.

For a split band at rank $d\ge2$, the [bare test](../../Lean/Observables/BandTwoBare.lean) and [operator test](../../Lean/Observables/BandTwoPhysical.lean) both give the full conclusion here at some positive rate.

The [square sequence](SQUARE-SEQUENCE.md) characterizes the scalar input at each prescribed rank with no assumed convergence rate. It also gives a sufficient condition on one cut per size.

The [rank-two test](TWO-ORDERS.md) uses one extra marked period selected by unmarked counts. Under the scalar bound at rank at most two, equality with the time-first limit is equivalent to convergence for every choice of $T\ge L$ along the same spatial exhaustion.

The [order-of-limits theorem](ORDER.md) permits exponentially long time periods under the same scalar hypothesis. Taking time to infinity first gives the same joint correlations at rank one, and at higher rank if the lowest band stays exactly degenerate eventually or the plane clover vacuum is unique.

At any fixed spatial periods the [cylinder theorem](CYLINDER.md) removes the time period and proves a common gap bound for the clover products. It allows the rate to depend on the base and uses no large-area assumption.

**Moving insertions.** Under the scalar trace bound the [plane correlations are continuous](MOVING-PLANE.md) away from collisions. Volume errors are uniform on compact separated sets. One sufficiently fine lattice schedule works for every finite product as the box grows.

**Order of limits at rank one.** [Both iterated limits and the simultaneous limit agree](RANK-ONE-ORDERS.md) for moving separated marks. The three physical periods may grow independently at any rate. Every positive rate below the thermal exponent works for both the lattice transfer spectrum and the cylinder theory above a common spatial threshold.

**Which excitation to test.** At every finite thermal rank, [three real two-point readings suffice](ELEMENTARY-SIGNAL.md). The excited clover sector is nonzero exactly when $C_{22}(2)-C_{22}(4)+C_{01}(2)>0$. Both contributions are nonnegative. Either a strictly positive mixed reading or a strict diagonal decrease will do.

**Off-diagonal fields.** Under the scalar hypothesis at any rank, [all three mixed clovers](MIXED-CLOVERS.md) are orthogonal to every stationary state. They cluster against arbitrary words. Their same-label two-point magnitudes either vanish together or all diverge at short distances.

**Exact gap.** Under the scalar and excitation hypotheses, [five readings per rational trial word](EXACT-GAP.md) give the largest common decay rate by an infimum. A simultaneous test of any proposed rate allows arbitrary growth of the trial list. At rank one all three periods and the cutoff may vary independently.

Three readings per word now suffice to obtain the same sharp exponent. This is also the optimal rate for clustering in every direction under the scalar and survival hypotheses.

The centered test and matrix count characterize ordinary clustering and the stationary dimension using rational words.

The joint signed test combines one square of purity at least $0.90$ with three two-point readings on any growing mesh family. It gives $m_*R>0.1$ and a unique clover vacuum. The scalar test alone also works down to $0.898242$.

## Input and conclusions

Work at unit coupling, nonnegative integer level $l$ and reference length one. First take the [fixed-torus continuum limit](../../Lean/Observables/FixedTorusFields.lean) with the signed regulator. Then grow the physical periods. Use the same reference subtraction for every box. In particular, the mean of a field can depend on the box.

The hypothesis [`ThermalBound.Scalar l r`](../../Lean/Continuum/YMCSVolume.lean#L1013) specifies a continuum log partition profile $P$, a bulk coefficient $z$, an integer $1\le d\le r$ and a number $\alpha>0$. With $F(t,x,y)$ the log profile on the rectangular torus, write

$$
Z_*(t,x,y)=\exp(F(t,x,y)-ztxy).
$$

For every fixed $K$ and all sufficiently large $L$, the adjusted trace must satisfy $|Z_*-d|\le \mathrm{pref}(d)e^{-\alpha L}$ whenever $t,x,y\in[L,KL]$. The two-cube test at rank one and the finite grid at any prescribed rank ceiling give direct sufficient inputs. The implications [`from_two_cubes` and `from_grid`](../../Lean/Observables/InfiniteCloverTheory.lean#L66) retain their quantitative hypotheses.

| Consequence of the scalar input | Precise scope |
|---|---|
| [Unique limiting products](../../Lean/Observables/BoxExhaustion.lean#L48) | Any finite list of the six labels at distinct fixed physical positions in $\mathbb R^3$. Real periods can grow independently with bounded aspect ratio. |
| [Exponential approach](../../Lean/Observables/BoxTranslations.lean#L90) | There is a common $\rho>0$. For each such product $P_0$ there is $C_{P_0}$ such that for every fixed $M$, eventually for all three periods in $[4n/3,Mn]$, the error is at most $C_{P_0}e^{-\rho n}$. The starting index can depend on $M$ and the product. |
| [Reflection positivity](../../Lean/Observables/BoxPositiveLimit.lean) | A single positive form for arbitrary finite families of products in the open positive-time half-space. Lengths and labels can differ. |
| [Joint Hilbert space](../../Lean/Observables/BoxStateSpace.lean) and [time flow](../../Lean/Observables/BoxEvolutionFlow.lean) | Dense linear span of those products, a unit invariant vector, and a strongly continuous symmetric contraction semigroup shifting every product forward in Euclidean time. |
| [Common gap](../../Lean/Observables/InfiniteCloverGap.lean#L39) | The entire orthogonal complement of the invariant subspace contracts by $e^{-\alpha t}$ in norm. |
| [Original bound](../../Lean/Observables/InfiniteCloverVacuum.lean) and [sharpening](FOUR-STRIPS.md) | At most $d$ independent invariant vectors. At $d=1$ every invariant vector is proportional to the empty word. |
| [Nontriviality test](../../Lean/Observables/InfiniteCloverDetection.lean) | One subexponential lower bound for a fixed time difference on growing continuum cubes suffices. |

The rate $\rho$ controls errors from the size of the enclosing box. A mass-gap estimate concerns increasing **time separation** within a product. The prefactor in the volume bound can depend on those separations.

## Proof of the volume estimate

### Two comparisons for the same slab

Keep the transverse periods fixed. Represent a word supported in one half of a short box by a matrix $A$ at the finite transfer approximation. Appending an empty slab on its far side multiplies $A$ by an empty transfer $D$. The [Frobenius inequality](../../Lean/Observables/SlabPadGram.lean) gives

```math
\|DA\|_{\mathrm{HS}}^2\le\|D\|_{\mathrm{HS}}^2\|A\|_{\mathrm{HS}}^2 .
```

The [signed limit](../../Lean/Observables/SlabPadRaw.lean) passes from the matrix approximations to the Wilson measure. In a reflected norm squared, growing the full length from $c$ to $c+u$ costs at most

$$
K_{\rm pad}=\frac{Z(c)Z(u)}{Z(c+u)}.
$$

Here and below the unchanged transverse lengths are implicit. All lengths in these formulas are physical lengths. The proof uses compatible integer counts before taking limits. The [volume subtraction cancels](../../Lean/Observables/SlabPadLimit.lean) exactly. The limiting ratio is unchanged if $Z$ is replaced by $Z_*$.

For the expectation itself, the [two-length comparison](../../Lean/Continuum/YMCSOrbit.lean#L1820) gives a different factor,

```math
|\langle A\rangle_{c+u}-\langle A\rangle_c|^2
\le \|A\|_{\mathrm{RP},c}^2
 \left|\frac{Z(c)Z(c+2u)}{Z(c+u)^2}-1\right|.
```

For comparable large lengths the first factor $K_{\rm pad}$ stays bounded, while the absolute ratio defect in the second inequality goes to zero exponentially. Both statements hold for the same signed field measurements. See the [word comparison](../../Lean/Observables/BoxWordPad.lean) and [bounds for real lengths](../../Lean/Observables/BoxRealPrice.lean).

### Controlling all reflected products

Translate the original product into the positive octant. Reflect it in any subset of the three coordinate planes, producing eight copies. Track the expectation of every subset of these copies. Each subset is a finite product of separated insertions on every sufficiently large fixed box. [Fixed-torus convergence](../../Lean/Observables/BoxWordLimit.lean) therefore supplies a finite starting bound. For a mixed label each reflection has its tensor parity. The [pair identity](../../Lean/Observables/BoxWord.lean) retains these signs and uses their unit modulus in bounding the norm.

Reflection Cauchy–Schwarz bounds a product straddling a plane by the two reflected half-products. Those are among the subsets already tracked. Apply the first comparison and [rotate the axes](../../Lean/Observables/BoxWordCycle.lean). Starting from a smaller cube, three extensions reach a rectangular box. A constant cost per doubling gives [polynomial growth](../../Lean/Observables/BoxWordBound.lean), sufficient to absorb the reflected norms into the exponential trace error in the second comparison.

The [integer-box argument](../../Lean/Observables/BoxWordSequence.lean) sums a geometric series. For arbitrary real periods the proof attaches [three slabs](../../Lean/Observables/BoxRealThree.lean) to an integer cube with side $2n/3$ and compares directly with that cube. [Integer lifts](../../Lean/Observables/BoxLifts.lean) handle periodic seams and [translations](../../Lean/Observables/BoxTranslations.lean) remove the initial octant restriction.

For the older [diagonal time theorem](VOLUME.md), the fields are centered on the **current** torus. Changing a period changes the centering. A singleton controls this difference by reflection positivity. Expanding the shifted product involves all subsets of the corners. [The bound per insertion](../../Lean/Observables/SlabPadCenter.lean) absorbs that expansion. [The rectangle is a face](../../Lean/Observables/SlabPadFace.lean) of the limiting array, so [its growth test](../../Lean/Observables/SlabPadTest.lean) follows as well. The resulting [three diagonal time laws](../../Lean/Observables/SlabPadGap.lean) have a common spectral exclusion interval under the scalar condition.

## Reconstruction and the common gap

Let $P,Q$ be positive-time products. Pair $P$ with the time reflection of $Q$, multiplying by the product of the reflection signs of its labels. Opposite time supports prevent cross-collisions. [Finite reflection positivity](../../Lean/Observables/BoxPositiveForm.lean) passes through both limits. The [positive semidefinite form](../../Lean/Observables/BoxStateForm.lean) on finite linear combinations gives a Hilbert space by separated completion. The [empty product](../../Lean/Observables/BoxVacuum.lean) is a unit vector fixed by all time translations.

For a product shifted by $t$, let $g_R(t)$ denote its reflected norm squared on the cube of side $2R$. Positivity of a two-by-two form and translation invariance give $2g_R(t)\le g_R(0)+g_R(2t)$. Fix $b$ larger than the absolute coordinates in the product. With $R=b+2^nt$, periodicity [moves the far endpoint](../../Lean/Observables/BoxClockRange.lean) back to the fixed positions at shift $-b$. Its coefficient after [iteration](../../Lean/Observables/BoxClockDouble.lean) is $2^{-n}$. Both fixed products converge, giving contraction in the limit. [Symmetry and boundedness](../../Lean/Observables/BoxEvolutionSpan.lean) extend the argument to sums, including null vectors.

For [strong continuity](../../Lean/Observables/BoxTimeRegular.lean), the time maps $T$ satisfy

```math
n\|T(nt)(x-T(t)x)\|^2\le\|x\|^2-\|T(nt)x\|^2.
```

Every strictly positive-time product is the forward shift of another such product through a positive interval. The inequality gives continuity there. Density and contraction then give strong continuity throughout the Hilbert space.

### Common gap on the generated space

For each positive-time product $x$ let $v_x$ be its state and $R_x(j)=\mathrm{Re}\langle v_x,T(j)v_x\rangle$. The Hilbert space includes all finite products at distinct positive-time points with arbitrary labels. Put

```math
D_x(j)=R_x(2j)-2R_x(2j+1)+R_x(2j+2)
      =\|T(j)(I-T(1))v_x\|^2 .
```

[The exact criterion](../../Lean/Observables/BoxGapTest.lean#L76) identifies $D_x(j)\le e^{-2\alpha j}D_x(0)$ for all $x$ and all integers $j\ge0$ with $`\|T(t)y\|\le e^{-\alpha t}\|y\|`$ for **every real $t\ge0$** and every $y$ orthogonal to the invariant subspace. This includes combinations, limits of words and null vectors. [The new implication](../../Lean/Observables/SlabSwapDecay.lean) proves that estimate from the scalar trace hypothesis with its original exponent $\alpha$.

#### Two placements

Use transverse periods $6n+2$. The short time period is $2n$, the long one $6n+2$. Fix $x$ before growing the boxes. Eventually it fits strictly inside $(0,n)$ with room for every clover. At the finite polynomial approximation let $Y$ represent its short half and let $U,V$ denote empty slabs of lengths $n,n+1$. The placements at shifts $n,n+1$ have matrices $VYU,UYV$. For arbitrary complex matrices of the same size,

$$
\Vert VYU-UYV\Vert_{\mathrm{HS}}^2
\le 4\left(\Vert U\Vert_{\mathrm{HS}}^2\Vert V\Vert_{\mathrm{HS}}^2-
  (\mathrm{Re}\ \mathrm{tr}(V^\ast U))^2\right)\Vert Y\Vert_{\mathrm{HS}}^2.
$$

[Subtract](../../Lean/Observables/SlabSwapGram.lean) the real orthogonal projection of $V$ on $U$ in both terms and apply the triangle inequality. The proof handles $U=0$ separately. No Hermiticity of $Y$ is needed. [Joining at both ends](../../Lean/Observables/SlabSwapMask.lean) uses one finite gate and the same expansion of the marked function. [The signed limit](../../Lean/Observables/SlabSwapSigned.lean) precedes division by a partition function.

[Translation of each link](../../Lean/Observables/SlabSwapSites.lean) identifies the central crop with the unshifted crop of a translated field. On the [common mesh](../../Lean/Observables/SlabSwapMesh.lean) take one integer block approaching physical length $1/3$. The two literal translations use $3n$ and $3n+3$ blocks. Both keep the original reference subtraction. The four reflected terms use the product of parities on the reflected side and the same time index reversal $i\mapsto-i-1$ as the original positive form. [Entrywise convergence](../../Lean/Observables/SlabSwapPair.lean) passes all four through the fixed-torus limit.

Write $Z_j$ for the adjusted trace at time $j$ with these transverse periods. Define $D^{(n)}_x(j)$ by the reflected squared norm of the difference between shifts $j$ and $j+1$ on the long cube. The [normalized bound](../../Lean/Observables/SlabSwapLimit.lean) is

```math
D^{(n)}_x(n)\le
4\frac{Z_{2n}^2}{Z_{4n}}
 \frac{Z_{2n+2}Z_{4n}}{Z_{6n+2}}
 \left|\frac{Z_{2n}Z_{2n+2}}{Z_{2n+1}^2}-1\right|
 \left|\|x\|^2_{\mathrm{RP},\mathrm{short}}\right|.
```

Every ratio cancels the bulk term. The first two stay bounded, the third is $O(e^{-2\alpha n})$ by the trace estimate at shortest side $2n$ and aspect bound four. The short norm converges by fixed-product convergence. Thus [one late reading](../../Lean/Observables/SlabSwapLate.lean) per cube satisfies $e^{2\alpha n}D^{(n)}_x(n)\le C_x$.

#### From late to fixed times

Let $`W_j=e^{2\alpha j}D^{(n)}_x(j)`$. Apply [reflection positivity to four translates](../../Lean/Observables/SlabSwapConvex.lean) with coefficients $e^{\alpha j},-e^{\alpha j},-e^{\alpha(j+2)},e^{\alpha(j+2)}$. Common translation identifies the mixed terms at the midpoint. Hence $`2W_{j+1}\le W_j+W_{j+2}`$, including at zeros. The [discrete chord inequality](../../Lean/Observables/SlabSwapChord.lean) gives

$$
W_j \le (1-j/n)W_0+(j/n)C_x .
$$

Take $n\to\infty$ at fixed $j$. Only products with fixed insertions need a volume limit in this step. This proves the claimed rate even when $C_x$ depends on the word. [The scalar, grid and two-cube statements](../../Lean/Observables/InfiniteCloverGap.lean) apply it to the reconstructed flow.

### How many invariant vectors can survive?

The [four-strip estimate](FOUR-STRIPS.md) gives dimension at most $d$ and the [stationary algebra](SECTORS.md) identifies the sector projections. The integer weight theorem controls the probabilities. The earlier argument below remains useful for the two-sided comparison.

[The two-sided dimension bound](../../Lean/Observables/SlabRankDimension.lean) is $1\le \dim\ker(I-T(1))\le d^2$. The kernel consists exactly of vectors fixed at all times. The square arises because both ends of the marked matrix carry a transfer index. An equality with the thermal multiplicity is not established.

Use another geometry with transverse periods $6n$, short time $2n$ and long time $6n$. Write $U$ for the empty length $n$, $V=U^2$ and $Y_i$ for $k>d^2$ marked matrices of length $n$. At a finite gate the squared Hilbert–Schmidt norm of the map $X\mapsto UXU$ on the matrix space is $`\|U\|_{\rm HS}^4`$. [Bessel's inequality on each output entry](../../Lean/Observables/SlabRankRows.lean) gives the same upper bound for the sum of squared image norms of any orthonormal family. In the span of the $UY_iU$ [choose a direction](../../Lean/Observables/SlabRankPick.lean) with at most the average cost. For $Y=\sum b_iY_i$ the result is

```math
\|b\|_\infty=1,\qquad
k\|VYV\|_{\rm HS}^2\le \|U\|_{\rm HS}^4 \|UYU\|_{\rm HS}^2 .
```

If the images are dependent, take a nonzero relation instead. Here the coefficient norm is the maximum modulus. Put $A=Z_{2n}, B=Z_{3n}, D=Z_{4n}, E=Z_{6n}$ for this geometry. The [error calculation](../../Lean/Observables/SlabRankError.lean) first allows any real multiplier $x$ in $V-xU$. Its squared norm is $D-2xB+x^2 A$ at the finite approximation, with the corresponding unnormalized traces. Allowing free $x$ postpones division until after the [signed limit](../../Lean/Observables/SlabRankSigned.lean). Then choose $x=B/A$. For $f=A^2/D$, $g=AD/E$, $p=AD/B^2-1$ and arbitrary $\delta>0$, the [dimensionless inequality](../../Lean/Observables/SlabRankCost.lean) for the long and short reflected squared norms $L(b),R(b)$ becomes

```math
\delta\,[k-(1+\delta) f^2(1+p)^2] L(b)
\le 2k(1+\delta)fg(2+p)p\,R(b).
```

The same $b$ occurs on both sides. Its choice may depend on the regulator. [Compactness and domination](../../Lean/Observables/SlabRankIntegral.lean) handle the polynomial approximation. [Entrywise convergence on the coefficient sphere](../../Lean/Observables/SlabRankStable.lean) gives the [continuum box inequality](../../Lean/Observables/SlabRankFixed.lean), including words of different lengths.

Now $f,g\to d$ and $|p|=O(e^{-2\alpha n})$. With $\delta=1/(2d^2)$, the left coefficient has a [strictly positive lower bound](../../Lean/Observables/SlabRankRate.lean). Extract a limit of coefficient vectors on the unit sphere. Weighted [interpolation for whole combinations](../../Lean/Observables/SlabRankChord.lean) at rate $\alpha/2$ and convergence at fixed shifts give [a unit coefficient vector](../../Lean/Observables/SlabRankLimit.lean) for which $T(j)\sum_i b_i v_i\to0$. This auxiliary rate is enough for the rank proof. The gap estimate above retains $\alpha$.

This combination is [orthogonal to every invariant vector](../../Lean/Observables/SlabRankSpace.lean). Its coefficients are nonzero as a family, but the vector itself could be null. Thus any $d^2+1$ projected words are dependent. Their span is finite dimensional and closed. Density of the original words gives the bound on the entire invariant subspace. [At rank one](../../Lean/Observables/InfiniteCloverVacuum.lean) it is the line through the empty word.

### A surviving excitation

The [finite signal test](FINITE-SIGNAL.md) bounds the error in an infinite-volume expectation explicitly from a single eight-copy product and the thermal purity. It gives a one-size criterion at rank one and a version under a repeated-spectrum hypothesis.

For a split band at any prescribed rank $d\ge2$, the [sixth moment estimate](../../Lean/Observables/SplitSixth.lean) gives the [joint criterion](SPLIT-SIGNAL.md). The marked products are taken on one cube even with nonzero splitting.

The norm estimate allows the excited subspace to be zero. A separate test is essential. The following [finite-box equivalence](../../Lean/Observables/InfiniteCloverDetection.lean) holds under the scalar condition. On a cube of side $2n$ let $S_n(x)$ be the reflected squared norm of the difference between $x$ and its shift by one, with both positions fixed as $n$ grows. Then

$$
\text{a nonzero excitation exists}
\quad\Longleftrightarrow\quad
\exists x\ \forall \rho>0,\quad S_n(x)>e^{-\rho n}
\quad\text{for arbitrarily large integers }n .
$$

A polynomial lower bound on an unbounded sequence would suffice. Indeed $S_n(x)$ converges exponentially to $D_x(0)$ by [fixed-position volume estimates](../../Lean/Observables/InfiniteCloverWindow.lean). A zero limit would force exponential decay. Positivity on each individual lattice alone leaves that possibility open. Alternatively, a [strictly positive reflected Gram matrix](../../Lean/Observables/InfiniteCloverSignal.lean#L85) of size greater than the squared rank ceiling forces an excitation.

At rank one the same criterion works with just the reflected covariance $V_n(x)$, the reflected norm squared minus the squared modulus of the mean. In infinite volume write $`V(x)=\|v_x\|^2-|\langle\Omega,v_x\rangle|^2`$. [Exponential clustering](../../Lean/Observables/InfiniteCloverCluster.lean) holds for arbitrary words and every $t\ge0$,

$$
|\langle v_y,T(t)v_x\rangle-\langle v_y,\Omega\rangle\langle\Omega,v_x\rangle|
\le e^{-\alpha t}\sqrt{V(x)V(y)} .
$$

At higher rank, subtracting only the empty word can leave invariant contributions. Use the difference test there. The scalar estimate and one lower bound are still open for the interacting theory. This argument makes no claim about collisions, relativistic continuation or completeness of the clovers in other sectors.

## Verification

Run the [library checks](../BUILD.md) with the pinned Lean build. The spectral chain ends in [`InfiniteCloverDetection`](../../Lean/Observables/InfiniteCloverDetection.lean).
