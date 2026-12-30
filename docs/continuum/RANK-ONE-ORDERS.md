# Rank one and the order of limits

For more than one low state see the general lattice bound and classification of periodic limits. Different orders can select different probability vectors when several sectors are visible.

[Three limits](../../Lean/Observables/LatticeOrdersAll.lean) · [Time first](../../Lean/Observables/LatticeTimeFirst.lean) · [Uniform rates](../../Lean/Observables/LatticeRatesAll.lean) · [One-square input](SQUARE.md) · [Higher ranks](MOVING-PLANE.md) · [Build](../BUILD.md)

**25 December 2026.** Work at unit coupling, nonnegative integer level $l$ and reference length one. Assume [ThermalBound.Scalar](../../Lean/Continuum/YMCSVolume.lean#L1013) with rank ceiling **one**. This is a hypothesis on continuum partition functions. A [single short-time purity bound](SQUARE.md) suffices. Neither the rank-one input for the interacting theory nor a nonzero excited clover vector is established here.

**Which excitation to test.** At every finite thermal rank, [three real two-point readings suffice](ELEMENTARY-SIGNAL.md). The excited clover sector is nonzero exactly when $C_{22}(2)-C_{22}(4)+C_{01}(2)>0$. Both contributions are nonnegative. Either a strictly positive mixed reading or a strict diagonal decrease will do.

The joint signed test combines one square of purity at least $0.90$ with three two-point readings on any growing mesh family. It gives $m_*R>0.1$ and a unique clover vacuum. The scalar test alone also works down to $0.898242$.

## Which limits agree

Fix any finite list of the six clover labels. Their lifted physical positions may vary and must tend to pairwise distinct limits. The following results use the original signed lattice measurements and the same [plane values](INFINITE-CLOVERS.md).

**The spacing can shrink and the three physical periods can diverge at four independent rates.** No ratio between the periods is assumed. The same value results in all of the following procedures.

* [fixed_lattice_all](../../Lean/Observables/LatticeEvery.lean) gives an infinite-volume limit at each sufficiently fine fixed spacing for every fixed finite pattern of lattice sites. [fine_start](../../Lean/Observables/LatticeJoint.lean) supplies a single spacing threshold independent of the pattern.
* [infinite_first](../../Lean/Observables/LatticeReading.lean) then takes the spacing to zero. Integer windings identify the lifted positions, and one common translation places them in positive coordinates. Auxiliary periods need no growth condition here because the infinite-lattice value already discards the enclosing box.
* [joint_all](../../Lean/Observables/LatticeArbitrary.lean) applies directly to the signed lattice readings in the simultaneous limit. [three_limits](../../Lean/Observables/LatticeOrdersAll.lean) identifies this value with the lattice infinite-volume procedure and the continuum-first limit. [moving_all](../../Lean/Observables/LatticeOrdersAll.lean) also applies directly to arbitrary continuum periods and moving points. The proof accommodates positions crossing a boundary of the torus.
* [order_everywhere](../../Lean/Observables/LatticeTimeFirst.lean) gives the cylinder route. First remove the time period at each fixed positive spatial base in the continuum, then send both spatial periods to infinity independently. Separation modulo the spatial periods is automatic eventually. At sufficiently large fixed spatial periods, [every diverging time schedule](../../Lean/Observables/LatticeRatesAll.lean) also works during refinement in the cylinder construction.

At general finite rank the [common refinement schedule](MOVING-PLANE.md) remains useful. The proof here uses the quadratic improvement of the error for **one** leading state. Several nearly coincident leading weights would invalidate that step.

## An unmarked starting test

Write $F(t,x,y)=\log Z(t,x,y)$ on the lattice, with time first. Write $\lambda_0(x,y)$ for the largest transfer weight. For $t\ge2$ put

$$
s(t,x,y)=F(t,x,y)-t\log\lambda_0(x,y),\qquad
d(t,x,y)=2F(t,x,y)-F(2t,x,y).
$$

The other normalized weights $u_j=\lambda_j/\lambda_0$ satisfy
$e^{s(t,x,y)}-1=\sum_{j>0}u_j^t$. Thus $s$ is nonnegative and decreasing in time and $s\le d\le2s$. [Squaring the nonnegative sum](../../Lean/Observables/LatticeCooling.lean) gives

$$
e^{s(2t,x,y)}-1\le(e^{s(t,x,y)}-1)^2,\qquad
s(2t,x,y)\le4s(t,x,y)^2\quad(s(t,x,y)\le1/2).
$$

Define $A_i=e^{-2^i}/82944$. The [Ready condition](../../Lean/Observables/LatticeRates.lean) at a single integer $t\ge2$ with $\beta\ge0$ asks for $s(t,x,y)\le A_0$ at $`x,y\in\{t,2t\}`$. It suffices to bound the four **bare** log ratios $d$ by $A_0$. At a sufficiently large fixed physical size $L$ the continuum ratios are strictly smaller by the rank-one hypothesis. The reference contributions [cancel exactly](../../Lean/Observables/LatticeInitial.lean). Consequently [SmallStart.boot](../../Lean/Observables/LatticeBoot.lean) gives Ready along every refining family with $at\to L$. Here $a$ denotes lattice spacing. We use $t=2r+2$ with $r=\lfloor L/(2a)\rfloor+1$.

## Propagation to every spatial rectangle

Cyclicity of the signed partition function and $0\le nF(t)-tF(n)\le n s(t)$ for $n\ge t$ give the [spatial comparison](../../Lean/Observables/LatticeCross.lean)

$$
t s(t,x,y)\le x\big(2s(t,t,y)+s(t,y,2t)\big)\qquad(x\ge t)
$$

and its analogue in the other direction. The unchanged side can be short. A corner error $\varepsilon$ gives $9K^2\varepsilon$ on $[t,Kt]^2$. Taking $K=4$ and doubling time gives the [next four corners](../../Lean/Observables/LatticeCorners.lean) at cost $82944\varepsilon^2$. Since $A_{i+1}=82944 A_i^2$, this closes at all scales $u=2^i t$.

[Ready.wide](../../Lean/Observables/LatticeWide.lean) strengthens the estimate to

$$
s(n,x,y)\le36 A_i\qquad (n\ge u,\ t\le x,y\le 2u).
$$

Indeed, to reach $4u$ before doubling time, two sides at least $u$ cost $144 A_i$. If just one is long, use the spatial comparison once with the previous bound $36 A_i$, costing at most $432 A_i$. Two short sides already satisfy the bound. Squaring at doubled time closes the same induction because $4\cdot432^2\le36\cdot82944$.

For **any** $x,y\ge t$, choose $i$ large enough to include both. Each nonleading weight satisfies $u_j^{2^it}\le e^{-2^i}$, giving [Ready.gap](../../Lean/Observables/LatticeSpectrum.lean), $u_j\le e^{-1/t}$. In particular [uniform_gap](../../Lean/Observables/LatticeUniform.lean) gives $R,\delta>0$ such that

$$
a<\delta,\quad ax,ay\ge R
\quad\Longrightarrow\quad
\lambda_j/\lambda_0\le e^{-a/R}\quad(j>0).
$$

The proof takes $R=2L$. The rate is a conservative physical bound for the bare transfer spectrum, independent of the shape and area. A nontrivial continuum signal needs a separate estimate.

## Carrying the marked observables

Start at the same cube after a fixed translation. Bound the readings for **all subsets** of the eight reflected copies of the word by $H\ge1$. A fixed lattice needs only finitely many readings after a possible further doubling. On refining lattices [finite_seed](../../Lean/Observables/LatticeFixed.lean) obtains one common bound from the separated fixed-torus limits at the starting size.

At scale $u=2^i t$ an exact doubling costs at most two in each direction by reflection positivity and [the partition ratio](../../Lean/Observables/LatticeCharges.lean). Hence all subset bounds on the new cube are at most $8^{i+1}H$. For a final change of one length from $u$ to $b\ge u$ the variance factor is

$$
\left|\frac{Z(u)Z(2b-u)}{Z(b)^2}-1\right|\le4\varepsilon
$$

when the thermal errors at those lengths are at most $\varepsilon\le1/4$ on that transverse base. Odd final counts are allowed. [The marked comparison](../../Lean/Observables/LatticeExtend.lean) then costs $\sqrt{4H'\varepsilon}$ for a bound $H'$ on the paired readings. Keep the unreflected face in the changed direction. Its new bound is at most $2H'$.

For transverse counts between $u$ and $Ku$, put $\varepsilon_i=9K^2 A_i$. [The total allowance](../../Lean/Observables/LatticeBill.lean)

$$
B_i=\sum_{j=0}^2\sqrt{4\cdot 2^j 8^i H\varepsilon_i}
$$

falls by at least a factor two per step from $i=5$. [Summing](../../Lean/Observables/LatticeSum.lean) and [choosing the last cube](../../Lean/Observables/LatticeSelect.lean) give a bound uniform in the number of further doublings. [via_cubes](../../Lean/Observables/LatticePass.lean) first compares to one fixed intermediate cube of physical size tending to $2^i L$, applies the fixed-torus theorem there, and then lets $i$ grow. This is why there is no need to estimate the continuum approximation error on a growing torus.

## Independent side lengths

The last step above gave a result for comparable spatial periods and arbitrarily long time. To reach **all** rectangles, choose the shortest count $a$ and rotate it to the first direction. Double the cube until its width $u$ satisfies $u\le a<2u$. Change the first count to $a$ and retain only subsets on its unreflected face.

The key detail in [Flat.pad](../../Lean/Observables/LatticeFlat.lean) is that copying and joining in another direction preserves this face restriction. [The thermal bound](../../Lean/Observables/LatticeSpan.lean) now applies even after the fixed count $a$ drops far below the current width. Continue [doubling the other two sides](../../Lean/Observables/LatticeHold.lean) until the shorter one lies in the next factor of two. Finish the shorter side and finally the longer one. [Both possible orders](../../Lean/Observables/LatticeLast.lean) work.

For $i\ge5$ and all counts at least $2^i t$, [all_boxes](../../Lean/Observables/LatticeEvery.lean) bounds the distance to that cube by $3B_i$ with $K=2$. This estimate survives arbitrarily many doublings of the last pair. To recover continuum-first convergence, [compose the fixed-torus approach filters](../../Lean/Observables/LatticeApproach.lean) with the filter of growing physical boxes. The joint result holds on the composite filter. Each inner limit exists, and closed distance bounds pass to it. The time-first proof uses the same argument again with the infinite-time limits.

## Preserving the rate

Suppose the rank-one adjusted thermal trace has error at most $C e^{-\mu L}$ on comparable boxes, in the sense of the scalar hypothesis. Fix $0<\sigma<\rho<\mu$. At a sufficiently large fixed $L$, the [log bound](../../Lean/Observables/LatticeSharpSeed.lean) makes all four starting costs strictly less than $e^{-\rho L}/(36\cdot82944)$. This leaves room for cutoff errors. The first spatial comparison costs at most $36$. Thereafter [the induction](../../Lean/Observables/LatticeSharpStep.lean) controls **every** transverse pair between the initial width $t$ and $2u$, where $u=2^it$. Before doubling time the worst factor is $144$. Since $4\cdot144^2=82944$, the [normalized heat mass](../../Lean/Observables/LatticeSharpRate.lean) satisfies

```math
\frac{Z(2^it,x,y)}{\lambda_0(x,y)^{2^it}}\le1+e^{-\rho\,2^i L}.
```

* [GridRate](../../Lean/Observables/LatticeSharpGrid.lean) gives $\lambda_j/\lambda_0\le e^{-\sigma a}$ for every $j>0$ on every sufficiently fine lattice with both physical spatial sides at least $2L$. The inequality uses $at\to L$ and $\sigma<\rho$.
* [sharp_heat](../../Lean/Observables/LatticeSharpHeat.lean) passes the bound to each continuum base by fixing a large enough $i$ first. Leading multiplicity is an integer bounded by the heat mass, which is strictly below two. Each normalized positive nonleading weight at time $2^iL$ is bounded by the exponential remainder, so its energy difference is at least $\rho$.
* [AllBases](../../Lean/Observables/LatticeSharpBase.lean) gives one invariant line, a common gap and exponential convergence of marked expectations on every such cylinder. The gap and the convergence exponent can both be taken to be $\sigma$. Prefactors may depend on the base and product. [sharp_everywhere](../../Lean/Observables/LatticeRatesAll.lean) combines the conclusions with the [simple-top cylinder theorem](SIMULTANEOUS.md), removing its scheduling restriction on these bases.

The threshold depends on the chosen strict subrate. This argument neither claims a threshold for $\sigma=\mu$ nor infers a nonzero clover excitation from a bound on the spectrum.
