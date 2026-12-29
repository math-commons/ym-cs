# The bulk pressure is independent of the order of limits

[Joint theorem](../../Lean/Observables/BulkBoxJoint.lean) · [Finite lattice](../../Lean/Observables/BulkBoxLattice.lean) · [Continuum](../../Lean/Observables/BulkBoxBulk.lean) · [Replay](../BUILD.md)

**25 December 2026.** For positive coupling, every integer level and every positive reference length, the signed partition function has a finite reference-normalized log density in infinite physical volume. The continuum limit, the thermodynamic limit and every simultaneous path give the **same** value. All three periods can grow independently. This requires no scalar rank or gap hypothesis.

## Observable and normalization

Use the actual signed partition function with gauge projection and fermions, and the positive trace identity. At spacing $a$, let the period counts be $(t,x,y)$ in time-first order, all at least two. Use the regularizing reference cube of count $s$ with $as\to S>0$. At $\beta=4/(ag_2)$ measure

$$
 p_a(t,x,y)=\frac{\log Z_a(t,x,y)}{a^3txy}
             -\frac{\log Z_a(s,s,s)}{(as)^3}.
$$

The [exact identity](../../Lean/Observables/BulkBoxPrice.lean) identifies this with the real log of the reference-normalized partition function divided by the observed physical volume. The subtraction is essential. The result depends on the chosen reference normalization.

For fixed spacing and reference, [`first_volume`](../../Lean/Observables/BulkBoxWedge.lean) gives the limit as the counts diverge. When $a\to0$ this value tends to the bulk density of the fixed-torus continuum profile with reference $S$, by [`lattice_first`](../../Lean/Observables/BulkBoxFirst.lean). Refining first gives that same profile at every fixed box, whose density tends to the same number. Finally [`joint`](../../Lean/Observables/BulkBoxJoint.lean) treats $a\to0$ with $at,ax,ay\to\infty$ at arbitrary relative speeds.

## A finite enclosure

Write $D(T,X,Y)=F(T,X,Y)/(TXY)$ for the log density. Use physical periods in the continuum and integer counts for the per-site lattice version. Write $D_L=D(L,L,L)$. In either setting, with $z$ the corresponding limiting density,

$$
 0\le D_L-z \le \frac{27}{8}(D_L-D_{3L}).
$$

This gives both an upper and a lower estimate for $z$ from two cubes. For $0<L\le R\le\min(T,X,Y)$ the [continuum surface estimate](../../Lean/Observables/BulkBoxBulk.lean) is

$$
 0\le D(T,X,Y)-z\le\frac{3L}{R}(D_L-z).
$$

In particular, the bound for the total log partition function above its bulk term on an $R$ cube is of order $R^2$. A bounded total remainder would require stronger information.

For a square of side $L$ let $p_0(L)=\log\lambda_0(L,L)/L^2$ where $\lambda_0$ is the continuum weight at one unit of time. Equivalently $p_0=-E_0/L^2$. The [spatial version](../../Lean/Observables/BulkBoxBulk.lean) gives $p_0(L)\to z$ and

$$
 0\le p_0(L)-z \le \frac94\big(p_0(L)-p_0(3L)\big).
$$

The factor $9/4$ also applies at **fixed finite time** when comparing the two squares to any larger square of side at least $3L$. This is what reduces the single-scale rank test to two spatial squares.

## Proof

On one fixed cross section, the residual $F(t)-t\log\lambda_0$ is nonnegative and nonincreasing. In the positive heat trace this follows by dividing every weight by the largest. The [continuum](../../Lean/Observables/BulkBoxContinuous.lean) and [lattice](../../Lean/Observables/BulkBoxLattice.lean) forms imply that $D$ decreases with each period and that

$$
 t(D(t)-D(u))\le s(D(s)-D(u)),\qquad s\le t\le u.
$$

Set $t=3s$. For any upper bound $B\ge D(s)$, this yields $B-D(u)\le(3/2)(B-D(3s))$. Cyclic symmetry allows [two or three successive applications](../../Lean/Observables/BulkBoxCorners.lean), keeping the same $B$ throughout. The three-axis bound supplies a finite lower bound on the decreasing cube densities. Passing to the limit gives [the interval and rate](../../Lean/Observables/BulkBoxRate.lean).

For the joint theorem take two comparison cubes with counts $n,3n$ at the same cutoff, $an\to L$. The [lower endpoint](../../Lean/Observables/BulkBoxFirst.lean) of their lattice interval converges to its continuum counterpart. Monotonicity puts every larger box below the small cube and above the infinite-lattice pressure. Increase $L$ to make these bounds coincide in the limit. No uniform cutoff rate on growing tori is required.

The result controls the volume term. It leaves the interacting scalar estimate and the nonzero clover signal open. The [rank-one correlation theorem](RANK-ONE-ORDERS.md) explains what is known about the same orders of limits for local fields.
