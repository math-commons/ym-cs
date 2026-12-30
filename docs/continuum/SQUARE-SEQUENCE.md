# Three partition functions on each growing square

For a rank **ceiling**, the single-square theorem permits one fixed physical size. The thin-slab test even permits adjacent time counts. The sequence below is useful for specifying the **exact** rank.

[Result](../../Lean/Observables/OctaveBare.lean) · [Conditional cut test](../../Lean/Observables/OctavePhysical.lean) · [Infinite volume](INFINITE-CLOVERS.md) · [Build](../BUILD.md)

**Theorem and open input, 25 December 2026.** At any prescribed integer $d\ge1$ there is an equivalent test for thermal rank $d$ using only spatial squares. No exact degeneracy, predetermined rate of convergence or small initial reading is required. The interacting estimates on those squares remain open.

**One new partition function per scale.** The successive volume test characterizes finite thermal rank using boxes of sides $(12\cdot6^n R,3^n R,3^n R)$. Any finite upper bound on $(54\log Z_n-\log Z_{n+1})/53$ at all large sizes, on arbitrarily fine common cutoffs, suffices. The limit after cutoff removal gives $\log d$. An equivalent criterion uses only ground energies on consecutive spatial squares.

The combined comparison for a split band of rank $d\ge2$ uses one initial upper bound and one lower bound per doubling. The three partition functions at each doubling can all use square spatial bases.

The [order-of-limits theorem](ORDER.md) permits exponentially long time periods under the same scalar hypothesis. Taking time to infinity first gives the same joint correlations at rank one, and at higher rank if the lowest band stays exactly degenerate eventually or the plane clover vacuum is unique.

## Which numbers to check

Choose any $R>0$, put $q=\sqrt2$, $L_n=q^n R$, and work in time-first order. At scale $L=L_n$ take meshes tending to the box $(L/4,L,L)$. Use the same spatial counts and the same mesh spacing for time counts $m,2m,4m$. Denote the corresponding full signed partition functions by $Z_1,Z_2,Z_4$. The [replicated periods](../../Lean/Observables/RawWindow.lean) keep the reference fixed. Only ratios are used, so an extensive change of normalization cancels.

For every $e>0$, at every sufficiently late $n$, require both

$$
 d\log\frac{Z_1^2}{d Z_2}\le e,\qquad
 d\log\frac{Z_2^2}{d Z_4}\ge -e
$$

on the same arbitrarily fine meshes approaching that box. The approximating spatial counts may be equal. Exact equality at cutoff is unnecessary. The cutoff limit is taken separately at each physical size. The two inequalities can have a common error tending to zero as slowly as desired.

For positive coupling, integer level and positive reference length, [three_iff](../../Lean/Observables/OctaveBare.lean) identifies this test with the existence of a bulk price $z$ such that the continuum log partition profile $F$ has

$$
 F(t,x,y)-ztxy \longrightarrow \log d
$$

uniformly for comparable large sides, up to the [choice of length unit](../../Lean/Continuum/RankUniform.lean). The [rank upgrade](../../Lean/Observables/OctaveRank.lean) gives exponential accuracy at some positive rate. For unit coupling, nonnegative level and reference one, [ThreeTraces.clovers](../../Lean/Observables/OctaveBare.lean) gives the [joint clover theory](INFINITE-CLOVERS.md), a common gap and between one and $d^2$ invariant vectors counted by dimension. A positive-energy signal is still a separate question. See the [one-cube signal test](FINITE-SIGNAL.md) at rank one or the [split-band test](SPLIT-SIGNAL.md) for $d\ge2$.

At rank one the [one-square criterion](SQUARE.md) needs just two partition functions at a single size. The advantage of the sequence test is that it also accommodates split low energies at any prescribed higher rank.

## Why squares suffice

Write $G=F-\log d$, $X(t)=G(t,t,t)$ and
$h(s;x,y)=d(2G(s,x,y)-G(2s,x,y))$.
The [two mesh ratios](../../Lean/Observables/OctaveRaw.lean) bound the limits at $s=L/4$ and $s=L/2$ on opposite sides. Monotonicity in time squeezes both to zero. The [heat moment inequality](../../Lean/Observables/BandExtension.lean) applied twice gives the same conclusion at $s=L$ and $s=2L$. The [endpoints](../../Lean/Observables/OctaveCounts.lean) and [convexity around the central value](../../Lean/Observables/OctaveChord.lean) give

$$
 \sup_{1/4\le u\le4}|G(uL,L,L)-uX(L)|\longrightarrow0 .
$$

The remaining issue is how the slopes on different squares fit together. Set $t=L_n$, $X=X(t)$, $Y=X(qt)$, $Z=X(2t)$, and suppose the displayed errors on these three squares are at most $\eta$. Use a single intermediate box $M=G(t,qt,2t)$. Cyclic rotation and convexity in each length give [three inequalities](../../Lean/Observables/OctaveFaces.lean),

$$
\begin{aligned}
 M &\le 2(2-q)X+(q-1)Z/2+\eta,\\
 (2-q)M &\ge qY-(2-q)Z/2-q\eta,\\
 (q-1)M &\ge qY/2-(2q-2)X-(3-q)\eta .
\end{aligned}
$$

Define $J(t)=Y-2qX$. [Eliminating](../../Lean/Observables/OctaveDrift.lean) $M$ gives
$`J(qt)\ge\max\{3J(t)/4,2J(t)\}-24\eta`$.
The log trace per unit volume is nonincreasing in each side, so [the jumps are bounded above](../../Lean/Observables/OctaveScales.lean) by $(2q-1)\log d$. Any persistent positive jump would violate this bound. Negative jumps are damped. The [two recursions](../../Lean/Observables/OctaveSqueeze.lean) imply $J(L_n)\to0$. Since $q^2=2$,

$$
 X(2t)-8X(t)=2qJ(t)+J(qt)\longrightarrow0.
$$

Finally, abbreviate $F(it,jt,kt)$ to $F_{ijk}$. The [fit calculation](../../Lean/Observables/OctaveFit.lean) bounds the ordinary five-box tests

$$
 \Delta=\tfrac18(F_{111}+3F_{113}+3F_{133}+F_{333})-F_{222},\qquad
 \log B=(3F_{111}-F_{113})/2 .
$$

If the linearity errors on $t,4t$ and the two cube doubling errors starting at $t,2t$ are at most $\eta$, then $\Delta\le2\eta$ and $|\log B-\log d|\le\eta$. This invokes the existing [finite-rank iteration](../../Lean/Continuum/RankStable.lean). Its limiting integer is identified by $\log B$. Conversely, comparable-box convergence gives both strict inequalities with any positive slack at late sizes and hence the mesh test.

## A single transfer cut per size

On the calibrated positive transfer tower take the physical time $L/4$ and the spatial lengths $L,L$. Write $A$ for the corresponding positive power of the finite panel. [Often](../../Lean/Observables/SquareWidthLimit.lean) requires that for every $\delta>0$, at all sufficiently late sizes and arbitrarily late panel indices,

* [LocalBand](../../Lean/Observables/CutSandwich.lean) has rank budget $d$ and missed population budget $\delta$.
* $`d\,\mathrm{Tr}(A^2)/\mathrm{Tr}(A)^2\le1+\delta`$ on the same panel.

The second condition uses just the first two times. To see why it controls the next doubling, let $X_i$ be the limiting heat weights at $L/4$, in decreasing order, with sum $S$. The first condition gives $\sum_{i<d} X_i\ge(1-\delta)S$. The second gives $d\sum_i X_i^2\le(1+\delta)S^2$. [Expanding the squares](../../Lean/Observables/SquareHeadLoss.lean) yields

$$
 \sum_{i<d}(dX_i-S)^2\le3d\delta S^2 .
$$

For $u=\sqrt{3d\delta}\le1/2$, [the width estimate](../../Lean/Observables/SquareWidthCost.lean) gives $X_0\le(1+4u)X_{d-1}$. Applying the range bound to the squared weights gives the [two costs](../../Lean/Observables/SquareWidthPanel.lean)

$$
 h(L/4;L,L)\le4d\delta,\qquad h(L/2;L,L)\ge-192d^2\delta .
$$

## Using conditional Poincaré estimates

[ClassTest](../../Lean/Observables/OctavePhysical.lean) supplies both conditions from one decomposition. Use positive cuts summing to $A$, with probabilities $p$ proportional to their traces and normalized states $F_i$. Disintegrate $p=\sum_z a_z q_z$ into at most $d$ classes. Let $M_z=\sum_i q_z(i)F_i$. The two bills in [Grouped](../../Lean/Observables/SquareGrouped.lean) are as follows.

1. Within each class use the integrated estimate to bound the mean squared Hilbert–Schmidt deviation from $M_z$ by $v_z$. Require
   $\sum_i p_i(1-\mathrm{Tr}(F_i^2))+\sum_z a_z v_z\le\delta$.
   This pays for the trial band, with no cost for variation between class means.
2. For each ordered pair $z\ne w$, choose any effect $0\le Q\le I$ with $\mathrm{Tr}((I-Q)M_z)+\mathrm{Tr}(QM_w)\le e_{zw}$. Require
   $d(\sum_z a_z^2+2\sum_{z\ne w}a_z a_w e_{zw})\le1+\delta$.
   This pays for balance and separation. For equal masses on $d$ classes it suffices that every $e_{zw}\le\delta/(2d)$.

The [binary readout estimate](../../Lean/Observables/SquareSeparator.lean) gives $\mathrm{Tr}(M_zM_w)\le 2 e_{zw}$ by splitting with $Q,I-Q$. Expanding the [purity of the mean](../../Lean/Observables/SquareClasses.lean) and bounding each diagonal purity by one proves the second panel condition. Different pairs may use different effects. The variance estimate alone allows coincident classes and cannot establish the desired multiplicity.

[The calibrated implication](../../Lean/Observables/OctavePhysical.lean) keeps the fermion transfer and the prescribed cutoff. Constructing suitable cut classes and readouts for it as the area grows is the outstanding physical input.
