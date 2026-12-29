# Moving insertions and simultaneous removal of the two cutoffs

See the volume-dependent estimate for a quantitative bound after refinement. The [fixed-torus derivatives](CLOVER-RESPONSE.md) concern time response at finite periods.

[Continuity](../../Lean/Observables/MovingPlane.lean) · [Joint limit](../../Lean/Observables/DiagonalPlane.lean) · [Rounded lattices](../../Lean/Observables/DiagonalExact.lean) · [Infinite volume](INFINITE-CLOVERS.md) · [Proof replay](../BUILD.md)

**25 December 2026.** Work at coupling one, nonnegative integer level and reference length one. Under the scalar trace condition, the infinite-volume clover correlations are continuous on separated configurations. One refinement schedule suffices for **every finite product** of the six fields. This is a conditional plane result. The compact approximation by fixed torus correlations along the schedule is unconditional.

**Order of limits at rank one.** [Both iterated limits and the simultaneous limit agree](RANK-ONE-ORDERS.md) for moving separated marks. The three physical periods may grow independently at any rate. Every positive rate below the thermal exponent works for both the lattice transfer spectrum and the cylinder theory above a common spatial threshold.

## Moving marks after the fixed-torus limit

Fix any finite label list $p$. A configuration $\xi$ is a list of points in $\mathbb R^3$. Separation means the points are pairwise distinct. Write $C_{p,L}(\xi)$ for the continuum correlation with the three periods $L_i$ and periodic fractions $\xi_{ji}/L_i$. Denote the plane value by $C_p(\xi)$.

Under [the scalar condition](INFINITE-CLOVERS.md) at any finite thermal rank, [compact_boxes](../../Lean/Observables/MovingCompact.lean) gives $\mu>0$ common to all products. For each compact set $U$ of separated configurations there is a finite $H$ such that for every $M$, all sufficiently large $n$ and all periods $4n/3\le L_i\le Mn$,

$$
 \sup_{\xi\in U}|C_{p,L}(\xi)-C_p(\xi)|\le H e^{-\mu n}.
$$

Every such configuration fits without collisions even modulo these periods. Both the prefactor and the starting index may depend on $p,U$. The starting index can also depend on $M$. [plane_continuous](../../Lean/Observables/MovingPlane.lean) and [moving_limit](../../Lean/Observables/MovingPlane.lean) give continuity and convergence to $C_p(\xi)$ whenever the physical points tend to $\xi$ and the periods go to infinity with bounded aspect ratios. Nothing is asserted at collisions.

The proof first moves the limiting configuration into the positive octant. Choose a sufficiently large starting cube. For each subset of the eight reflected copies, the [fixed-torus limit](FIXED-TORUS.md) gives a continuous function of all the points near this configuration. Finitely many subsets give [one common bound](../../Lean/Observables/MovingSeed.lean). The [polynomial bound](../../Lean/Observables/MovingGrowth.lean) on larger reflected norms uses that same starting value throughout the neighborhood. Compare the cubes of indices $n,n+1$ to the same cube of index $3n$ using [three slab extensions](../../Lean/Observables/MovingSlab.lean) from each. Summing the exponential errors gives a uniform bound to the plane. A [translation](../../Lean/Observables/MovingNear.lean) and a finite subcover finish the proof.

## A single mesh schedule for all finite products

For a lattice observation with side counts $N_i$, spacing $a$, sites $s_{ji}$ and integer winding numbers $w_{ji}$, the physical periods and coordinates are

$$
 L_i=aN_i,\qquad x_{ji}=L_i(s_{ji}/N_i+w_{ji}),\qquad n=\left\lceil\max_i L_i\right\rceil.
$$

The unconditional [spacing theorem](../../Lean/Observables/DiagonalSchedule.lean) gives a positive nonincreasing sequence $\delta_n\to0$. One may prescribe any positive error sequence $\eta_n$ in advance. If $a\le\delta_n$ then the actual signed correlation and its fixed-torus value at these **actual** positions differ by less than $\eta_n$ whenever

* all periods are at least one,
* the product has at most $n$ factors,
* the lifted fractions lie in $[-1/4,1/4]$, and
* distinct physical sites are at least $e^{-n}$ apart in the maximum norm.

The comparison uses [compactness of this domain](../../Lean/Observables/DiagonalDomain.lean) and finitely many products at each $n$. These conditions hold eventually for every fixed product whose positions converge to distinct points when all periods diverge, even if their ratios are unbounded. The estimate gives existence of $\delta_n$ without a numerical lower bound.

With $\eta_n=e^{-n}$, comparable periods and the scalar condition, [joint_plane](../../Lean/Observables/DiagonalPlane.lean) gives the same limit $C_p(\xi)$ as the iterated construction for all such observations with $a\le\delta_n$. The mesh requirement concerns only the largest period and the level. It is independent of the labels and positions.

For example, on a cube of side $n+1$, take $j+2$ reference cells, spacing $1/(j+2)$ and $(n+1)(j+2)$ cells on each axis. [Round each position down](../../Lean/Observables/DiagonalRound.lean) in lattice units and reduce modulo the period, keeping its winding number. [cubic_limit](../../Lean/Observables/DiagonalExact.lean) gives a single sequence $J(n)$ such that **any** $j(n)\ge J(n)$ eventually suffices. [trials_plane](../../Lean/Observables/DiagonalExact.lean) also derives this directly from the paired matrix test. Neither input is established here for the interacting infinite-volume theory.
