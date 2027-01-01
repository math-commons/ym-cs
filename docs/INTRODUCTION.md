# The three-dimensional SU(2) construction

We construct continuum correlations in a three-dimensional SU(2) gauge theory at every integer level $k$. A heavy Wilson fermion determinant defines the level. We integrate its full complex weight, including the phase.

**On a fixed rectangular three-torus**, the normalized partition function converges to a strictly positive number. The six renormalized fields corresponding to $\mathrm{tr}(B_i B_j)$, with $B_i=\tfrac12\epsilon_{ijk}F_{jk}$, have unique continuum correlations for every finite product at distinct physical points.

**Why believe this is Yang–Mills–Chern–Simons theory?** The determinant produces a Chern–Simons phase on [smooth background fields](#lattice-weight-and-the-meaning-of-the-level). Convergence alone leaves a physical question open. Can we still detect the effect of that phase once we integrate over fluctuating gauge fields and remove the lattice cutoff?

We chose a [parity-odd correlation of two local fields](#a-parity-odd-continuum-observable) because reflection symmetry forces it to vanish in pure Yang–Mills at every positive coupling. On sufficiently small cubic tori, we prove that the full normalized gauge integral gives a nonzero continuum correlation at levels $k=1$ and $k=-1$ for the short separations specified below. Its imaginary part has opposite signs at the two levels, and its leading short-distance coefficient agrees exactly with the [perturbative prediction for YM–CS](continuum/MATCHING.md).

The agreement gives strong quantitative evidence that the Chern–Simons term survives removal of the regulator with the predicted level-one normalization. The leading coefficient tests the quadratic part of the Chern–Simons term. To probe the non-Abelian interaction independently, we need a further observable or a controlled correction beyond tree level.

**On sufficiently small cubic tori**, we also obtain subsequential limits for correlations of thin Wilson squares. Each square has a **fixed positive physical side length** in the continuum limit. For a sufficiently small square and its time translate at the same position, the connected correlation is strictly positive and decreases strictly up to half a period. A fixed nonzero spatial momentum also detects time dependence. Different subsequences could still give different correlations.

**In the large-volume limit**, we determine the bulk pressure. Infinite-volume field correlations and a nontrivial vacuum mass gap remain open. The [claims report](../REPORT.md) gives the precise hypotheses.

## The four-dimensional Yang–Mills input

The overall organization of our ultraviolet analysis owes much to [OpenAI’s four-dimensional construction of Wilson Yang–Mills theory](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317). We draw on both its mathematical methods and its Lean formalization. For example, following OpenAI’s [treatment of the stationary field](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Push/STATIONARY_UNIFORM/ImplicitRadius.lean), we separate local solvability of the stationary equations from the [estimates that give a radius of analyticity uniform in volume and blocking depth](../Lean/Regulator/UniformStationary.lean#L62-L73). We also use the [four-dimensional free gauge field proofs](#lean-dependencies) directly.

Our approach follows the tradition of [Tadeusz Bałaban’s constructive renormalization group for lattice gauge theories](#references). Bałaban minimizes the action at fixed block averages and expands around the resulting background field. He used this multiscale approach to establish ultraviolet stability for three-dimensional pure lattice gauge theories. Here the gauge integral also carries a complex fermion determinant.

At each blocking step in the free theory, we fix the coarse links and minimize the fine quadratic action with a penalty for disagreement between the block averages and the prescribed coarse links. The [minimum gives the next quadratic action](../Lean/Kernels/FreeValue.lean#L27-L64). The minimizing field interpolates the coarse data back to the fine lattice.

OpenAI’s [finite-torus equations](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Next/FREE_KERNELS/Primal.lean#L63-L74) relate the two actions and the interpolation. Their Fourier analysis and lattice differential calculus yield [bounds on curvature and its lattice differences](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Next/FREE_KERNELS/Current.lean#L56-L63) that hold uniformly over the preceding blocking steps. This uniformity is essential because the number of steps grows without bound in the continuum limit.

In three dimensions $g_3^2$ has units of mass. We keep it fixed and set $\beta=4/(a g_3^2)$ as the spacing $a$ goes to zero. Blocking by a factor $\ell$ changes $\beta$ to $\beta/\ell$. This lets us remove arbitrarily many fine scales while stopping at fixed physical resolution.

In YM–CS we [transfer the quadratic recursion to three dimensions](#the-free-curvature-estimate). We then estimate the nonlinear corrections, control the complex determinant and [prove positivity at a time cut](#two-uses-of-positivity) for this regulator.

The fermions serve a different purpose from the light degrees of freedom in QCD. Their bare mass stays fixed in lattice units, so its physical magnitude grows like $1/a$. The determinant contributes a phase as well as a modulus to the gauge integral. Our observables are built from gauge links.

## Lattice weight and the meaning of the level

Put periodic SU(2) links on the torus. Write $W(U)=\sum_p(1-\frac12\ \mathrm{Re}\ \mathrm{tr}\ U_p)$, use product Haar probability $dU$, and let $d(U)=\det D_W(U)$ for one two-component fundamental Wilson fermion. The [cutoff prescription](../Lean/Regulator/TorusRegulator.lean#L100) is

$$
Z_k=\int e^{-\beta W(U)}d_k(U)\ dU,\qquad
d_k(U)=
\begin{cases}
d(U)^k & k>0,\\
1 & k=0,\\
\overline{d(U)}^{|k|} & k<0.
\end{cases}
$$

Thus $k=0$ gives three-dimensional pure Wilson theory. At $k=1$ we integrate one full determinant, including its modulus. Changing the sign of $k$ conjugates the weight. Throughout, $\langle O\rangle$ means inserting $O$ in this integral and dividing by $Z_k$.

The covariant shifts $S_j$ include an antiperiodic fermion sign across each of the three seams. With Wilson parameter one and bare mass $-1$ in lattice units, the operator is

$$
D_W=2I-\sum_{j=0}^2
\left(\frac{1-\gamma_j}{2}S_j+\frac{1+\gamma_j}{2}S_j^\dagger\right),
\qquad (\gamma_0,\gamma_1,\gamma_2)=(\sigma_2,-\sigma_1,\sigma_3).
$$

The heavy band has a parity-odd response on smooth backgrounds. For a fixed smooth Hermitian connection with $U_j=I+iaA_j+O(a^2)$, the smooth-background calculation gives the following leading term in the log of the weight, with trace in the fundamental representation,

$$
\log\frac{d_k(U_A)}{d_k(1)}
=\frac{ik}{4\pi}\int\mathrm{tr}
\left(A\wedge dA+\frac{2i}{3}A\wedge A\wedge A\right)+O_A(a)
$$

for fixed $k$ on the branch near the free links. This explains the sign and the choice of mass. The [short calculation](continuum/LEVEL.md) is a paper argument. The Lean theorem takes the determinant integral itself as the definition. It does not pass this smooth-field expansion through an integral over fluctuating links or identify an infrared topological level.

## The six local fields and their normalization

Write $B_i=\frac12\epsilon_{ijk}F_{jk}$. The lattice representative of $B_i$ uses the four plaquettes normal to $i$ meeting at $x$, each transported back to $x$ with the same orientation. These four leaves give the [clover](../Lean/Regulator/TorusObservables.lean#L46)

$$
X_i(x)=\frac1{8i}\sum_{\text{four leaves }P}(P-P^{-1}),\qquad
Y_{ij}(x)=\frac{\beta}{2}\ \mathrm{tr}(X_i(x)X_j(x)),\quad i\le j .
$$

On a smooth field $X_i\sim a^2 B_i$, so $a^{-3}Y_{ij}$ has leading term $2\ \mathrm{tr}(B_iB_j)/g_3^2$. This gives the engineering normalization. The quantum definition also fixes the additive constant by choosing a physical reference cube of side $R$.

For example, on a torus of periods $L$, the mixed two-point function is

$$
G_{01,01}^{L,R}(x,y)=
\lim_{a\to0}\left\langle Q_{01}^{(a,R)}(x_a)\ Q_{01}^{(a,R)}(y_a)\right\rangle_{L,a},
\qquad
Q_{ij}^{(a,R)}(x)=
\frac{Y_{ij}(x)-\langle Y_{ij}(0)\rangle_{R^3,a}}{a^3}.
$$

Both expectations use the same $k$ and spacing. The subtraction uses the nearest lattice realization of the **reference cube** even when the measured torus is much larger. This keeps one convention across volumes and preserves the volume dependence of the one-point functions. For the partition function one likewise subtracts the reference log density times the observed volume from $\log Z_k$. In the [Lean definitions](../Lean/Regulator/TorusLimit.lean#L33), `g₂` denotes $g_3^2$.

[`fixed_torus_limit`](../Lean/Observables/FixedTorusConstruction.lean) and the [uniqueness theorem](../Lean/Observables/FixedTorusFields.lean) say that any lattice sites approaching $x\ne y$ modulo the periods give the same answer. The periods themselves may approach $L$ through arbitrary admissible meshes. The result is continuous and the convergence is uniform on compact separated families. Taking $x=y$ would require additional control of contact terms.

## A parity-odd continuum observable

Take the cube of side $L$ for both measurement and reference subtraction. Put the $00$ field at time $d/2$ and the $01$ field at time $-d/2$ modulo $L$, at the same spatial position. The shear $01$ has zero mean. The resulting connected correlation is purely imaginary and changes sign under $k\mapsto-k$. For $k=0$ this forces zero at every positive coupling. For $k=\pm1$ the [continuum theorem](../Lean/Matching/PhysicalParity.lean) gives
$$
 \lim_{u\to\infty}d_u^5\langle Q_{00}(d_u/2)Q_{01}(-d_u/2)\rangle_k
   =-\frac{3i k g_3^2}{32\pi^3},
 \qquad d_u=\frac{L}{8v\ell^u}.
$$
Fix $g_3^2>0$. The proof chooses an odd block size $\ell\ge32$. Take $L$ sufficiently small, then take the integer $v$ sufficiently large, and hold both fixed. The mesh has already been removed at each $d_u>0$. The [bare integral check](../Lean/Matching/BareRatioCheck.lean) spells out this order of limits.

The [proof](continuum/PARITY-PROOF.md) keeps the determinant phase and the partition function in the multiscale comparison. Three Gaussian covariances connect the quadratic phase to the two clovers. Each covariance has a zero sum in microscopic curl coordinates. Subtracting a constant using that identity makes the error summable over all three scale indices. The centered calculation then gives the [Wilson slope and two Fourier integrals](continuum/ODD-COEFFICIENT.md). The result agrees with the tree-level prediction.

**What does this test measure?** Linearizing the continuum theory gives three free Maxwell–Chern–Simons fields, one for each color. Their gauge transformations are Abelian. Replacing the curvature in each clover by its linear part gives the same leading coefficient. The factor of three counts colors, and the calculation at this order does not probe the SU(2) structure constants.

The lattice density has [exact local SU(2) gauge invariance](../Lean/Regulator/GaugeLattice.lean#L164-L173). In a local SU(2) Chern–Simons term, this symmetry fixes the coefficient of the cubic term relative to the quadratic one. In our Hermitian convention the relative factor is $2i/3$, as the [smooth-background calculation](continuum/LEVEL.md#the-two-terms-that-survive) explains. Lean proves the value of the correlation in the full gauge integral. Inferring the cubic term assumes that the continuum response comes from a local SU(2) Chern–Simons term in the effective action. Establishing that effective action remains open.

## The free curvature estimate

How much does the minimizing fine field change when we vary a coarse link? For a clover we need the curl of this response. We start with the [Wilson quadratic form](../Lean/Kernels/FaceRows4.lean#L14-L39) and [match the three-dimensional recursion to the four-dimensional one at every blocking depth](../Lean/Kernels/Descent4G.lean#L27-L61).

Lift the three-dimensional linearized links periodically to a common cube, extend them constantly along an extra coordinate and set the extra link component to zero. Average over the copies on return. The [block averages respect these maps](../Lean/Kernels/Means.lean#L75-L110), and the [comparison of quadratic minima](../Lean/Kernels/Compare.lean#L83-L141) identifies the minimizing curl. The [resulting three-dimensional estimate](../Lean/Kernels/Descent4G.lean#L67-L78) has the form

$$
d_{\mathrm{fine}}S^0=R_\ell d_{\mathrm{coarse}},\qquad
\sup_x\sum_y e^{\mu\ \mathrm{dist}(x,\ell y)/\ell}
|R_\ell(x,y)|\le C\ell^{-2}.
$$

Here $S^0$ is the linearized interpolation and $d$ is lattice curl. A fine face carries the expected area factor $\ell^{-2}$, and distant coarse faces have exponentially little influence.

The [four-dimensional first-difference estimate](../Lean/Observables/FirstSheet.lean#L22-L44) gains another factor of $\ell^{-1}$. In three dimensions we [express a first difference of fine curvature in terms of first differences of coarse curvature](../Lean/Observables/FirstPhysical.lean#L23-L30). The exponentially weighted sum of the absolute coefficients is at most $C\ell^{-3}$. Both estimates hold uniformly across blocking depths and rectangular periods. The extra coordinate enters only in the quadratic comparison. The interacting gauge fields and fermions live in three dimensions throughout.

The [nonlinear argument](continuum/FIXED-TORUS.md) then controls the corrections to this interpolation in a common gauge. For the two clovers at $x$ and $y$, positive physical separation leaves room to compare their local representatives on successive grids. The proof obtains summable differences and [compares two coprime refinement factors](continuum/GRIDS.md). The latter step rules out a residual dependence on where the cutoff lies within a geometric sequence of scales.

### Lean dependencies

YM–CS imports [three modules](../Lean/Kernels/FaceRows4.lean#L1-L3) directly from OpenAI’s free gauge field library. To see how much of the library each proof uses, we followed references through the types and bodies of compiled Lean declarations in the first release with the [pinned dependencies](BUILD.md#pinned-dependencies). Each row counts distinct OpenAI modules and theorem records reached from that result, including indirect dependencies and generated lemmas. The counts exclude Lean and Mathlib.

| YM–CS result | OpenAI modules | OpenAI theorem records |
| --- | ---: | ---: |
| [Fixed-torus continuum limit](../Lean/Observables/FixedTorusConstruction.lean#L10) | 71 | 1,072 |
| [Wilson squares](../Lean/Signal/WSignedCubes.lean#L23) | 71 | 1,072 |
| [Bulk pressure](../Lean/Observables/BulkBoxJoint.lean#L52) | 70 | 984 |

All three proofs use the [curvature bound](../Lean/Kernels/Descent4G.lean#L69). The fixed-torus and Wilson-square proofs also use the [first-difference bound](../Lean/Observables/FirstPhysical.lean#L55). They reach the same set of OpenAI declarations, of which the pressure proof uses a subset.

## Two uses of positivity

**During blocking**, a rare set under a positive gauge measure can matter after division by a small signed partition function. The proof carries [three integrals through the same sequence of cuts](../Lean/Kernels/UniformThree.lean). With $d\mu=e^{-\beta W}dU$, the basic estimate on a discarded event $E$ is

$$
\left|\int_E d_k\ d\mu\right|^2
\le \mu(E)\int_E |d_k|^2\ d\mu .
$$

Both factors are nonnegative. Using the [same history](../Lean/Regulator/RecordedRun.lean#L45) makes their exceptional events line up. This controls the cost of discarding fields. A [separate comparison of the signed normalizations](../Lean/Kernels/UniformSigned.lean) tracks the scalar factors accumulated during blocking. [Restoring the original partition function](../Lean/Kernels/UniformScalar.lean) is essential because our two-point function is a ratio.

**At a time cut**, retain the fermion states. The [Wilson transfer calculation](../Lean/Regulator/LatticeTrace.lean) expresses the determinant using a trace over these states. Temporal gauge integration imposes Gauss’s law. For a reflected pair of half-histories the two amplitudes are adjoints, so gluing gives a squared norm. This is how the [positive finite trace](../Lean/Regulator/CellStrict.lean) and [reflection-positive clover products](../Lean/Continuum/CloverGram.lean) coexist with a complex link density.

For the six curvature fields, this gives **Osterwalder–Schrader reflection positivity** at every integer level in the fixed-torus continuum limit. The reflection conjugates coefficients and changes the sign of each field with exactly one time index. For $g_3^2=R=1$ and $k\ge 0$, sending the time period to infinity at fixed spatial periods gives a Hilbert space and a strongly continuous contraction semigroup. The [axiom-by-axiom guide](OS-AXIOMS.md) explains what remains for reconstruction on $\mathbb R^3$, including the infinite-volume limit of field correlations, distributional bounds, covariance under all proper rotations and vacuum clustering.

## Thin Wilson squares

First choose a sufficiently small side fraction $\alpha>0$, then a sufficiently small physical torus period $L>0$. Hold both fixed as the lattice is refined. With $N_n$ sites per direction, the lattice spacing is $a_n=L/N_n$ and each side of the square uses $\lfloor\alpha N_n\rfloor$ links. As $N_n$ grows, the physical side length satisfies

$$
a_n\lfloor\alpha N_n\rfloor
=\frac{L}{N_n}\lfloor\alpha N_n\rfloor
\longrightarrow \alpha L > 0.
$$

The mean of a single square can change with the cutoff. We divide by one mean per square. Write $W_n(t)$ for half the trace around a square in the time slice at fraction $t$ of the period. For a pair at the same spatial position the limiting ratio on the selected subsequence is

$$
G(t)=\lim_{n\to\infty}
\frac{\langle W_n(t)W_n(0)\rangle}{\langle W_n\rangle^2}.
$$

The connected part is $G(t)-1$. The [Wilson theorem](../Lean/Signal/WSignedCubes.lean) gives $G(1/4)>G(1/2)>1$.

The [proof of nonvanishing](wilson/SIGNAL.md) uses translated square currents to obtain a positive quadratic contribution. Subtracting a translate by half a spatial period isolates odd Fourier modes. At least one member of a finite list detects time dependence in every joint limit. Its physical momentum stays fixed as the lattice spacing goes to zero.

[Reflection positivity](wilson/VISIBILITY.md) gives the connection to the original square. Removing any finite set of modes leaves a positive thermal measure. Thus the sharp pair carries at least as much weight as the selected mode in the [detected energy interval](wilson/SIGNAL-ENERGY.md). These energies are differences between states on a finite torus. The result allows additional weight near zero.

The same subsequence gives [sharp correlations of unequal squares](wilson/SEPARATION.md) when their closed projections on each spatial axis have positive gaps. Here “sharp” means that we fix the spatial positions without averaging. General spatial offsets are available after averaging against continuous functions. Absolute single-loop normalization and uniqueness of the Wilson limits remain open.

## Infinite time and large spatial periods

In the unit normalization $g_3^2=R=1$ at $k\ge0$, we can send the time period to infinity on a [fixed spatial torus](continuum/CYLINDER.md). The decay rate can depend on the spatial periods. We can also send all periods to infinity for the [bulk pressure](continuum/BULK-PRESSURE.md), at every integer level. To see what information this loses, imagine $\log Z=pV+\log d+o(1)$. Dividing by $V$ recovers $p$ and erases $d$, the candidate multiplicity of the low-energy band.

A [sufficient estimate for infinite-volume clovers](continuum/INFINITE-CLOVERS.md) requires $\exp(\log Z-pV)$ to approach a positive integer exponentially fast on growing boxes of bounded aspect ratio. It would give a uniform decay bound off the stationary subspace. We would still need a [nonvanishing test](continuum/ELEMENTARY-SIGNAL.md) to show that any excited state survives. With axis 2 as time, a strictly positive real part of the limiting $Q_{01}$ pair at equal spatial positions and time separation 2 would suffice. Both interacting estimates remain open. The Wilson signal is a finite-volume result for a different observable.

## References

* Tadeusz Bałaban, [The variational problem and background fields in renormalization group method for lattice gauge theories](https://doi.org/10.1007/BF01229381), *Communications in Mathematical Physics* **102** (1985), 277–309.
* Tadeusz Bałaban, [Ultraviolet stability of three-dimensional lattice pure gauge field theories](https://doi.org/10.1007/BF01229380), *Communications in Mathematical Physics* **102** (1985), 255–275.
