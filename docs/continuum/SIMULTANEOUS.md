# Removing the cutoff and time circle together

[Theorem](../../Lean/Observables/RegulatedAll.lean) · [Time choice](../../Lean/Observables/RegulatedSchedule.lean) · [Cylinder](CYLINDER.md) · [Order of limits](ORDER.md)

**Proved in Lean, 25 December 2026.** At every fixed positive spatial pair $X,Y$ there is a single diverging time schedule on the refining lattices that yields all the [continuum cylinder correlations](CYLINDER.md). Every shorter schedule whose physical time still diverges gives the same answer. For a simple top heat weight every diverging schedule works.

**Moving insertions.** Under the scalar trace bound the [plane correlations are continuous](MOVING-PLANE.md) away from collisions. Volume errors are uniform on compact separated sets. One sufficiently fine lattice schedule works for every finite product as the box grows.

**Order of limits at rank one.** [Both iterated limits and the simultaneous limit agree](RANK-ONE-ORDERS.md) for moving separated marks. The three physical periods may grow independently at any rate. Every positive rate below the thermal exponent works for both the lattice transfer spectrum and the cylinder theory above a common spatial threshold.

## Statement

Use unit coupling, nonnegative integer level $l$ and reference length one. Spatial counts $m(w),j(w)\ge2$ on the project's refining reference meshes $w$ can vary with spacing $a$, with $am\to X$, $aj\to Y$. In Lean two spatial families are called beams. Integer lifts of all marked locations can vary too, provided their physical locations converge and the limiting points are distinct modulo the spatial torus. Negative times are allowed.

[SameCylinder](../../Lean/Observables/RegulatedAll.lean) means that **every** such finite product of the six reference-subtracted clovers, evaluated on a lattice with time count $N(w)$, converges to its continuum cylinder value. [simultaneous](../../Lean/Observables/RegulatedAll.lean) supplies an upper schedule $`N_*(w)`$ satisfying $`aN_*(w)\to\infty`$ and

$$
 aN(w)\to\infty,\quad N(w)\le N_*(w)\text{ eventually}
 \quad\Longrightarrow\quad \text{SameCylinder}.
$$

The theorem uses the same spatial families and upper schedule for all fixed products. It does not assert uniformity over products or spacings at growing spatial area. The cylinder state and its gap bound are the ones already obtained by removing the cutoff on fixed tori first.

## The unmarked rule

Let $d$ be the multiplicity of the top heat weight on the **continuum** spatial torus. It is finite by [edge_exists](../../Lean/Continuum/TorusStressLowest.lean). It need not be the top multiplicity at finite cutoff or the thermal rank at large area.

Use the project's integer tick $u(w)$ with $au(w)\to1/3$. At fixed spacing let $N_n=2u(w)n$ for $n\ge1$. All partition functions below use the current spatial counts and the **full signed** regulator. Select the largest integer $1\le n\le\lfloor1/a\rfloor$ that satisfies

$$
 n\log Z(N_n)-\log Z(nN_n)\ge (n-1)\log d-1.
$$

Use $N_*=N_n$. A fallback on meshes with no accepted index has no effect on the limit. The search is finite per mesh. It uses unmarked traces and the continuum multiplicity, which must be supplied to evaluate the rule. It is an existence result even when $d$ is unknown. The proof does not give a numerical complexity bound for evaluating the signed traces.

To see why it works, write $M_w(N)=Z(N)/\lambda_0(w)^N$ where $\lambda_0(w)$ is the top bare weight. The volume factor cancels in the displayed comparison. The normalized trace is at least one and decreases in $N$. For fixed $n$, $M_w(N_n)$ tends to the continuum normalized mass at time $2n/3$, which is at least $d$. Thus [each fixed trial eventually passes](../../Lean/Observables/RegulatedChoice.lean) and the selected $n$ tends to infinity. The [acceptance test](../../Lean/Observables/RegulatedRatio.lean) implies

$$
 M_w(N_n)\ge \exp\left(\log d-\frac{\log d+1}{n}\right).
$$

Any diverging schedule bounded above by this choice therefore retains at least $d$ states in the limit, in the sense of normalized mass. The [upper bound](../../Lean/Observables/RegulatedRetain.lean) follows by comparison with each fixed physical time and then sending that time to infinity. At $d=1$ the lower bound $M_w(N)\ge1$ is automatic.

## From traces to all clover products

Translate a fixed product $P$ so that its insertions are strictly in the positive half of an earlier time period $N_b$ with $b$ fixed and large. Once the lattice is fine enough the [integer positions](../../Lean/Observables/RegulatedPositions.lean) fit the same short slab for **all** larger periods. Write $P_w(N)$ for the signed expectation and $R_w(N_b)$ for the short reflected product. The [change of period](../../Lean/Observables/RegulatedChange.lean) and [mass comparison](../../Lean/Observables/RegulatedMass.lean) give

$$
 |P_w(N)-P_w(N_b)|^2\le |R_w(N_b)|
 \left(\frac{M_w(N_b)}{M_w(N)}-1\right),\qquad N\ge N_b .
$$

For each fixed $b$ the reflected product and the unmarked numerator converge by the fixed-torus construction. Under retention the denominator tends to $d$. As $b$ increases the numerator also tends to $d$ and the reflected product stays bounded by the cylinder theorem. The [resulting error vanishes](../../Lean/Observables/RegulatedCompare.lean). Translation invariance handles products straddling the original time origin.

The sufficient condition for an arbitrary schedule is $M_w(N(w))\to d$. This leaves open the behavior of products at times long enough to select a proper subset of a split low band. The unmarked pressure comparison in GROUND.md has no such restriction.
