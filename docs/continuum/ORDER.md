# When can time go to infinity first?

The periodic classification covers arbitrary aspect ratios at any finite thermal rank. The [integrated entropy test](ENTROPY.md) characterizes the stronger uniform separation condition discussed below.

[Order theorem](../../Lean/Observables/LongOrder.lean) · [Long boxes](../../Lean/Observables/LongBoxes.lean) · [Uniform gap](../../Lean/Observables/LongSharp.lean) · [Cylinder](CYLINDER.md) · [Joint limit](INFINITE-CLOVERS.md) · [Build](../BUILD.md)

**Conditional results in Lean, 25 December 2026.** Take the fixed-torus continuum limit first. Work at unit coupling, nonnegative integer level and reference length one. The [cylinder theory](CYLINDER.md) exists for each fixed positive pair $X,Y$ without further hypotheses. The conclusions below about growing spatial periods use the same scalar estimate as the [joint construction](INFINITE-CLOVERS.md).

**One new partition function per scale.** The successive volume test characterizes finite thermal rank using boxes of sides $(12\cdot6^n R,3^n R,3^n R)$. Any finite upper bound on $(54\log Z_n-\log Z_{n+1})/53$ at all large sizes, on arbitrarily fine common cutoffs, suffices. The limit after cutoff removal gives $\log d$. An equivalent criterion uses only ground energies on consecutive spatial squares.

The [marked thermal series](MARKED-TRACE.md) represents every separated product at each fixed spatial size. Its truncation bound gives the full thermal exponent in the error from removing the time circle.

The finite time test works at every thermal rank under the scalar hypothesis. At most $r-1$ extra periods per spatial base suffice at rank ceiling $r$. The choice uses the unmarked heat list and works for all fixed products.

The [rank-two test](TWO-ORDERS.md) uses one extra marked period selected by unmarked counts. Under the scalar bound at rank at most two, equality with the time-first limit is equivalent to convergence for every choice of $T\ge L$ along the same spatial exhaustion.

**Two limits at once.** At fixed spatial periods the [simultaneous cylinder theorem](SIMULTANEOUS.md) permits joint refinement and removal of the time circle. It gives one time schedule for every separated clover product. For a simple ground weight any diverging physical time works.

**Order of limits at rank one.** [Both iterated limits and the simultaneous limit agree](RANK-ONE-ORDERS.md) for moving separated marks. The three physical periods may grow independently at any rate. Every positive rate below the thermal exponent works for both the lattice transfer spectrum and the cylinder theory above a common spatial threshold.

**Off-diagonal fields.** Under the scalar hypothesis at any rank, [all three mixed clovers](MIXED-CLOVERS.md) are orthogonal to every stationary state. They cluster against arbitrary words. Their same-label two-point magnitudes either vanish together or all diverge at short distances.

The centered test and matrix count characterize ordinary clustering and the stationary dimension using rational words.

## Rank one

[order_at_one](../../Lean/Observables/LongOrder.lean) assumes $\texttt{ThermalBound.Scalar}\ l\ 1$. For each fixed product $P$ of the six clovers at distinct points,

$$
\lim_{X,Y\to\infty}\left(\lim_{T\to\infty} C_P(T;X,Y)\right)=C_P^{\rm plane}.
$$

The initial proof uses comparable spatial periods. [order_everywhere](../../Lean/Observables/LatticeTimeFirst.lean) now allows both periods to grow independently and permits moving marks tending to distinct points. Spatial separation is automatic eventually. [sharp_everywhere](../../Lean/Observables/LatticeRatesAll.lean) gives a common gap bound on every sufficiently large cylinder. The proof does not require a surviving excitation. For a finite test that includes one, see the [rank-one signal criterion](FINITE-SIGNAL.md).

## Arbitrary thermal rank

Write $F$ for the continuum log trace. Take the quantitative scalar hypothesis at rank $d\ge1$ with bulk coefficient $z$ and rate $\mu>0$. For each fixed $M$, eventually on all $T,X,Y\in[L,ML]$ it gives

$$
|e^{F(T;X,Y)-zTXY}-d|\le C e^{-\mu L}.
$$

In [long_boxes](../../Lean/Observables/LongBoxes.lean) the prefactor is the prescribed $\texttt{pref}\ d$. Put $L=2n$ and keep $X,Y\in[L,ML]$. For each $0\le\gamma<\mu/2$, there is $\kappa>0$ common to all products, with

$$
|C_P(T;X,Y)-C_P^{\rm plane}|\le K_P e^{-\kappa n}
\qquad (L\le T\le L e^{\gamma L}).
$$

Here $T$ is real. The starting size may depend on $P$ and $M$. This [simultaneous limit](../../Lean/Observables/LongPaths.lean) allows exponential growth in the temporal aspect ratio even when the lowest energies split. The [three-trace theorem](SQUARE-SEQUENCE.md) supplies the scalar hypothesis at some positive rate from a test on a sequence of squares.

If the first $d$ heat weights at a given base agree, the same bound there holds for **every** $T\ge L$. If they agree eventually for all these bases, [time_first](../../Lean/Observables/LongIterate.lean) also gives the bound for the cylinder limit. [uniform_rates](../../Lean/Observables/LongSharp.lean) then gives the iterated equality above and uniform cylinder gap bounds at every $0<\sigma<\mu$.

## Uniqueness on the measured space suffices

There is a second way to remove the upper limit on $T$, even for a split band. [order_from_vacuum](../../Lean/Observables/LateOrder.lean) assumes the scalar estimate at any rank and uniqueness of the invariant vector up to scalars in the **plane clover theory**. This suffices for the iterated equality and for exponential clustering on the plane. [joint_from_vacuum](../../Lean/Observables/LateOrder.lean) gives the same simultaneous limit for arbitrary $T\ge L$. This route does not give a uniform positive bound on all cylinder excitations.

The hypothesis has a direct [correlation test](../../Lean/Observables/LateCluster.lean). For each positive-time word $P$ write

$$
V(P)=\mathrm{Re}\left(\mathrm{sign}(P)C^{\mathrm{plane}}_{P\cup\Theta P}\right)-|C^{\mathrm{plane}}_P|^2 .
$$

Here $\Theta$ reflects positions in time and the sign is the product of the reflection parities. The plane vacuum is unique exactly when $V(P+j)\to0$ as the integer time shift $j$ grows for every such word. The forward direction uses the common gap. For the converse, [invariant vectors](../../Lean/Observables/LateVisible.lean) are orthogonal to all mean-subtracted words by symmetry of the semigroup and decay of their translates. Density determines them from their vacuum overlap.

A [wordwise version](../../Lean/Observables/LatePaths.lean) only asks for arbitrarily small reflected variance after translation of that word into positive time. The estimate also quantifies the obstruction. If a distance larger than $\varepsilon>0$ from the plane value occurs arbitrarily far along a comparable spatial exhaustion for some $T\ge L$, then **every** positive-time translate $Q$ of this positive-time word satisfies

$$
\varepsilon^2\le (d-1)V(Q).
$$

See [obstruction](../../Lean/Observables/LateOrder.lean) and the [displacement bound](../../Lean/Observables/LateDisplacement.lean). The formula holds with a scalar rank upper bound in place of $d$. It is a necessary condition for a discrepancy. A positive limiting variance alone does not force one.

## What can prevent a uniform thermal separation?

Choose a [heat list](../../Lean/Observables/LongBand.lean) $w_i$ in decreasing order at each base. Write $\Delta_i=-\log(w_i/w_0)$ for $w_i>0$. The scalar bound implies the [spread estimate](../../Lean/Observables/LongSpread.lean)

```math
0\le L\Delta_i\le2\sqrt{108 C}\,e^{-\mu L/2}\quad (i<d).
```

Every positive weight beyond these $d$ has $\Delta_i\ge\mu/2$ eventually. Thus [choice](../../Lean/Observables/LongChoice.lean) proves equivalence of eventual exact equality of the first $d$ weights and some uniform positive lower bound on all strictly positive thermal energy differences from the ground. At rank one equality is automatic. With exact equality the normalized trace excess is at most $7C e^{-\mu L}$, giving the sharper uniform bounds at each strict subrate.

This equivalence concerns the **full thermal spectrum**. A split inside the band need not be visible to the clovers. The argument does not show that the two orders of limits ever disagree.

## Why the comparison works

Translate the product into positive time. Set $M(t)=e^{F(t;X,Y)}/w_0^t$, the sum of the normalized heat weights to power $t$. It decreases, and the effective rank at $L$ bounds $M(L)$ above by $d+7C e^{-\mu L}$. The spread estimate gives $M(T)\ge d(1-\eta)$ in the displayed time window, with

$$
\eta=(C+2\sqrt{108 C})e^{-(\mu/2-\gamma)L}.
$$

Equal first weights give $M(T)\ge d$ at all times. In either case the [comparison cost](../../Lean/Observables/LongPrice.lean) obeys, eventually,

$$
0\le\frac{M(L)M(2T-L)}{M(T)^2}-1\le16\eta.
$$

The [reflected estimate](../../Lean/Observables/CylinderFixed.lean) bounds the squared change from time period $L$ by this cost times a reflected correlation at $L$. The [comparable-box theorem](INFINITE-CLOVERS.md) bounds that correlation and gives the limit at $L$. Combining the two errors gives the rate $\kappa=\min(\mu/2-\gamma,\rho)$ where $\rho$ is the rate in the comparable-box bound indexed by $n$.

For the observable uniqueness argument, subtract the [measured mean before the cutoff comparison](../../Lean/Observables/LateRaw.lean). The [continuum inequality](../../Lean/Observables/LateFixed.lean) has the connected variance at $L$ in place of the full reflected norm. The [trace ratio defect](../../Lean/Observables/LateMass.lean) is nonnegative and bounded above by $M(L)/M(T)-1\le M(L)-1$, with no upper restriction on $T$. Thus the squared displacement is eventually at most $|V_L(Q)|(d-1+7C e^{-\mu L})$ for each fixed translated word $Q$. First fix the translation to make $V(Q)$ small, then take $L$ large. The estimates do not assert exponential convergence uniform in unrestricted $T$ by this route.

For the interacting theory the open tasks are the scalar estimate and a strict positive-energy signal. The uniqueness assumption on the measured space at higher rank is also open. If the target includes a uniform gap in the full thermal spectrum on cylinders at higher rank, eventual exact degeneracy needs a separate proof.
