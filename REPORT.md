# Continuum SU(2) Yang–Mills–Chern–Simons theory in 2+1 dimensions

We prove continuum results for the SU(2) Wilson gauge action with a heavy Wilson fermion determinant. The integer level $k$ counts determinant powers, with complex conjugation for negative levels. We keep the phase of the determinant in the gauge integral. The results apply to [this regulator](docs/INTRODUCTION.md). A [smooth-background calculation](docs/continuum/LEVEL.md) motivates the Chern–Simons interpretation.

## Main claims

**Local fields have a unique continuum limit on every fixed rectangular three-torus.** At every integer level, the reference-normalized partition function converges to a strictly positive number. The six local fields $Q_{ij}$ are renormalized clover discretizations of $\mathrm{tr}(B_i B_j)$, where $B_i=\tfrac12\epsilon_{ijk}F_{jk}$. Their correlations converge for every finite product at pairwise distinct physical points. The limits are continuous and convergence is uniform on compact sets away from coincidences.

**Thin Wilson squares have nonzero, time-dependent correlations on small cubic tori.** This holds at every integer level. Choose a sufficiently small ratio of square side to period, then a sufficiently small fixed period. For a square and its time translate at the same spatial position, divide the pair expectation by the square of the single-loop mean. We construct subsequential limits $G(t)$ of this ratio with $t$ measured in periods. On the refinements of Section 2 each limit satisfies

$$
G(1/4)>G(1/2)>1.
$$

The connected part $G-1$ is positive even at half a period. In each joint limit, at least one fixed nonzero spatial Fourier mode detects time dependence. The same subsequence gives correlations at spatial displacements where the two squares have disjoint projections on both axes. **Uniqueness of the Wilson limits is open.**

**The bulk pressure has a unique infinite-volume limit.** The pressure result holds at every integer level. With fixed spatial periods and nonnegative level, we also construct infinite-time correlations of the local fields. Their spectral bound can depend on the spatial periods.

**The full normalized theory has a nonzero parity-odd continuum correlation.** Write $g=g_3^2>0$ and let $P_k(d)$ be the imaginary part of $\langle Q_{00}(d/2)Q_{01}(-d/2)\rangle_k$ at one spatial position, with time in direction 2. The shear mean vanishes, so the pair is connected. Use the measured cube for the reference subtraction. There is an odd block size $\ell\ge32$ such that for each sufficiently small fixed side $L>0$ and each sufficiently large fixed integer $v$, the [Lean theorem](Lean/Matching/PhysicalParity.lean) gives

$$
 d_u=\frac{L}{8v\ell^u},\qquad
 \lim_{u\to\infty} d_u^5 P_k(d_u)=-\frac{3kg}{32\pi^3},
 \qquad k=-1,0,1 .
$$

Take the mesh limit at each positive separation first. The [strict-sign theorem](Lean/Matching/ContinuumParity.lean) already distinguishes level one from pure YM3 at **every** positive coupling of the comparison theory. The distinction holds at a fixed physical separation once $u$ is large enough. The proof controls the complex determinant and the normalization of the gauge integral. This coefficient agrees with the tree-level prediction from three linearized Maxwell–Chern–Simons fields. [Local SU(2) gauge invariance](docs/INTRODUCTION.md#a-parity-odd-continuum-observable) ties the quadratic and cubic terms in a Chern–Simons action. The leading correlation does not test the cubic term independently.

**Infinite-volume field correlations and a nontrivial vacuum mass gap remain open.** On a small torus the Wilson result puts positive weight in a bounded interval of nonzero energy differences. It allows other weight arbitrarily close to zero. Section 3 gives sufficient estimates for a gap in the infinite-volume local-field theory.

[Introduction and conventions](docs/INTRODUCTION.md) · [Named Lean statements](Tests/Results.lean) · [Proof guide](docs/INDEX.md) · [Verification record](docs/verification.txt)

## 1. Fixed-volume fields, the cylinder and pressure

**Fixed torus.** For every $g_3^2>0$ (written `g₂` in Lean), every $k\in\mathbb Z$ and every reference length $R>0$, [`fixed_torus_limit`](Lean/Observables/FixedTorusConstruction.lean) proves [`FixedTorusLimit`](Lean/Regulator/TorusLimit.lean#L185). This includes a positive finite trace, a continuous strictly positive real limit of the reference-normalized partition function, and continuous correlations of any finite list of the six labels at distinct physical points. At spacing $a$ we subtract each field's mean on a reference cube and multiply the difference by $a^{-3}$. We normalize the partition function by subtracting the reference log density times the observed volume from $\log Z$. The [field theorem](Lean/Observables/FixedTorusFields.lean) gives uniqueness and compact uniformity. Meshes, periods and marked positions may vary, including through periodic seams. Coincident products and arbitrary local operators lie outside the theorem.

**Reflection positivity.** At every integer level, [`correlation_os`](Lean/Observables/FixedTorusOS.lean#L10-L12) proves reflection positivity for these continuum correlations on separated products in the open positive half-period. The [axiom guide](docs/OS-AXIOMS.md) explains the time-reflection signs and what remains open on $\mathbb R^3$.

**Leading parity-odd response.** The [mixed pair](docs/continuum/PARITY.md) is purely imaginary and odd under level reversal. Its nonzero value forces positive $00$ and $01$ autocorrelations. [Grid.fixed_cube_target](Lean/Observables/ParityScalarTarget.lean) chooses the cube and comparison controls before any tolerance. It bounds the difference between the continuum pair scaled by $d^5$ and the centered model up to a specified Gaussian remainder. The [proof](docs/continuum/PARITY-PROOF.md) expresses this remainder as a sum of triangles with three scale labels. A cancellation for each curl covariance makes the absolute sum tend to zero, uniformly in the allowed histories. The [strict Gaussian margin](Lean/Observables/ParitySurvival.lean) then gives the sign. The [evaluation](docs/continuum/ODD-COEFFICIENT.md) uses a [scale argument for the Wilson determinant](Lean/Matching/WilsonSlopeValue.lean) and [two limiting Fourier sums](Lean/Matching/CenteredSums.lean). The [source audit](docs/continuum/PARITY-AUDIT.md) traces the signed estimate and the Gaussian integrals to their definitions.

**Infinite time.** At unit coupling, reference length one and nonnegative integer level, each pair of fixed spatial periods $X,Y>0$ gives an [infinite-cylinder theory](Lean/Observables/CylinderTheory.lean). The clover products generate a common strongly continuous Euclidean time evolution with a positive lower bound on excitation energies. This bound can deteriorate as $X,Y$ grow. The orthogonal complement of the stationary states could also be zero. [The joint refinement result](docs/continuum/SIMULTANEOUS.md) specifies which simultaneous time and mesh limits are covered.

**Bulk pressure.** At every integer level the [pressure theorem](docs/continuum/BULK-PRESSURE.md) gives the same finite log density after reference subtraction in both orders of limits and on every simultaneous path with lattice spacing going to zero and all three physical periods going to infinity. The periods may grow independently. This identifies the coefficient of volume in $\log Z$. A term of order one in $\log Z$ disappears when divided by volume, yet that term can determine the number of low-energy states.

## 2. Wilson squares on a fixed cube

### The observable and the order of limits

Write $W_p(v,u)$ for half the fundamental trace around a thin spatial square of side label $p$ with lower corner $v$ at time $u$. For two squares we study

$$
K_n^{pq}(v,u)=
\frac{\langle W_p(v,u) W_q(0,0)\rangle_n}
{\langle W_p\rangle_n\langle W_q\rangle_n}-1 .
$$

The [comparison with the original integral](Lean/Signal/WSignedRatio.lean) keeps all configurations. The single-loop means are nonzero on sufficiently fine lattices. The ratio cancels a separate multiplicative normalization for each loop. An absolute continuum normalization of a single trace remains open.

The main result is [`IntegerLevel.wilson_squares`](Lean/Signal/WSignedCubes.lean). Its quantifiers matter.

1. Choose a sufficiently large odd dilation $\ell$ and any integer level $k$. The theorem supplies a side threshold $0<s_*\leq1$ and a lower bound on the integer $h>0$. Fix such an $h$ and an exponent $0<\theta<1$ controlling the estimate near coincident times.
2. Choose a sufficiently small side fraction $\alpha>0$ with $10\alpha\leq s_*$. Then choose a sufficiently small circumference $z>0$. The bound on $z$ can depend on $\alpha$. These thresholds are existential.
3. Refine with $N_n=10h\ell^n$ sites per axis and $\beta_n=N_n/z$. The square has $\lfloor\alpha N_n\rfloor$ links per side. In length units of $4/g_3^2$ the period is $z$ and the side tends to $\alpha z$. Both physical lengths stay positive as $n\to\infty$.

Every subsequence admits a [further common subsequence](Lean/Signal/WSignedJoint.lean) for all the limits below. We can include countably many side labels $s_p\in(0,s_*]$ of limiting side $s_p z/10$. The strict inequalities concern the chosen square $s_p=10\alpha$.

### Time dependence at a fixed position and at a fixed momentum

Let $u_n/N_n\to t$ with $0<t<1$. At zero spatial displacement define

$$
G(t)=1+\lim_n K_n^{pp}(0,u_n).
$$

The limit on the selected subsequence is independent of the time rounding. It is symmetric under $t\mapsto 1-t$, strictly above one and strictly increasing with $|t-1/2|$. For each fixed pair of lags at different distances from the midpoint, the [ordered difference](Lean/Signal/WSignedUniform.lean) has a strictly positive lower bound on the full fine-mesh tail for any chosen roundings. The same holds for the excess above one at a fixed interior lag. These comparisons do not imply full-sequence convergence.

The [Fourier result](Lean/Signal/WSignedSpectrum.lean) uses a finite list of integer momenta $m$ with odd first component. For each joint limit, some $m$ on that list has a real nonnegative connected correlation

$$
D_m(t)=\lim_n \frac1{N_n^2}\sum_v e^{2\pi i m\cdot v/N_n}K_n^{pp}(v,u_n).
$$

For constants $0<c<1/2$ and $\gamma>0$, this mode satisfies $D_m(t)-D_m(1/2)\geq\gamma$ and $D_m'(t)<-2\gamma$ throughout $0<t\leq c$. One list and one set of constants work for every extraction at the chosen scales. The selected index can depend on the limit. Its physical momentum $2\pi m/z$ stays fixed during refinement. The proof does not prescribe a specific low mode.

### Spectral weight in a common interval

For $|s|<1/2$ the two connected responses have unique positive finite measures

$$
G(1/2+s)-1=\int e^{sE}\ d\mu(E),\qquad
D_m(1/2+s)=\int e^{sE}\ d\nu_m(E).
$$

The variable $E$ is a signed energy difference times the period. The [sharp law dominates the sum over fixed spatial modes](Lean/Signal/WSignedDomination.lean), $\sum_m \nu_m\leq\mu$. For the selected mode there are constants $0<r<w$ and $\varepsilon>0$ such that

$$
\mu((-w,-r))\geq \nu_m((-w,-r))\geq\varepsilon,\qquad
\mu((r,w))\geq\varepsilon .
$$

These bounds hold for the [same interval in every joint limit](Lean/Signal/WSignedMeasured.lean) with the parameters above fixed. They need not persist as the volume grows. Uniqueness of each measure for a given correlation leaves open whether different subsequences give the same correlation.

The proof uses three steps.

* [Translated trial fields](docs/wilson/SIGNAL.md) give a positive quadratic contribution from the covariance of the two loop circulations. The signed comparison uses the same sequence of integrations for the pair and the individual means.
* [Subtracting a half-period spatial translate](Lean/Signal/WModeTrial.lean) selects odd horizontal frequencies. A finite Fourier approximation detects a change from the midpoint. The [energy estimate](docs/wilson/SIGNAL-ENERGY.md) turns this change into a lower bound on a bounded interval.
* [Reflection positivity survives removal of any finite set of spatial modes](Lean/Signal/WSignedRemainder.lean). Uniqueness of Laplace transforms gives the spectral inequality above. The [proof for the sharp square](docs/wilson/VISIBILITY.md) also explains the level reversal $k\mapsto-k$, which exchanges $m$ and $-m$.

### Spatial displacements

The same subsequence gives all continuous spatial tests. We can also fix the two positions without averaging when the projected closed intervals have positive gaps on **each** spatial circle. Explicitly, let $a$ be the displacement of the lower corner of $p$ from that of $q$, in fractions of a period. With $\alpha_p=s_p/10$ and $\alpha_q=s_q/10$, the [sharp convergence theorem](Lean/Signal/WSignedPositions.lean) applies for

$$
\alpha_q<a_j\bmod 1<1-\alpha_p,\qquad j=0,1.
$$

Convergence includes moving lattice approximations and is uniform on compact subsets of this region at interior times. The limit is locally Lipschitz in time and locally Hölder in space with exponent $1/(1+\theta)$.

For displacements in any compact subset with **both** projections separated, [the time integral](Lean/Separation/WOffsetStrong.lean) of the error to power $\rho$ tends uniformly to zero on the whole open time interval, including arbitrarily small lags, for $\rho>0$ and $\theta\rho<1$. With [one separated axis](Lean/Separation/WOffsetTransverse.lean) we may leave that coordinate sharp and integrate the other against a continuous test. The [separation proof](docs/wilson/SEPARATION.md) gives the geometry and estimates.

### The remaining spatial error

For each label $p$, write $G_p$ and $D_{p,m}$ for its ratio at zero displacement and its connected Fourier coefficients. Let $\mu_p$ and $\nu_{p,m}$ be their connected spectral measures. Their difference $\rho_p=\mu_p-\sum_m\nu_{p,m}$ is a [positive finite measure](Lean/Signal/WSignedDifference.lean). Its thermal correlation equals the [power that escapes every fixed spatial frequency range](Lean/Signal/WSignedMissing.lean). The continuous part of each mixed kernel has a [uniformly convergent Fourier series](Lean/Signal/WSignedSeries.lean) at each interior time.

This reduces the missing step for arbitrary displacements to a test at one time. For example, it suffices to show

$$
G_p(1/2)-1=\sum_{m\in\mathbb Z^2}D_{p,m}(1/2).
$$

The left side minus the right side is the total mass of $\rho_p$. If it vanishes for one label, [every pair involving that label](Lean/Signal/WSignedResolution.lean) has a sharp limit at all displacements on that subsequence. We have proved the [equivalence with spatial stability](docs/wilson/DECOMPOSITION.md). Vanishing of $\rho_p$ for the interacting squares remains open.

The [larger-square extension](docs/wilson/FLAT.md) and [spatial mean-square test](docs/wilson/MOMENTUM.md) remain paper arguments. General contours and higher loop products are open.

## 3. Infinite-volume clovers and the mass gap

### A sufficient thermal estimate

In the unit normalization write $F(T,X,Y)$ for the continuum log partition function. [`ThermalBound.Scalar`](Lean/Continuum/YMCSVolume.lean#L1013) requires a bulk coefficient $p$, some integer $1\le d\le r$ and an exponent $\alpha>0$ such that, for each fixed aspect bound $K$ and all sufficiently large $L$,

$$
\left|\exp(F(T,X,Y)-pTXY)-d\right|\le \mathrm{pref}(d)e^{-\alpha L},
\qquad T,X,Y\in[L,KL].
$$

Under this hypothesis, [`construct`](Lean/Observables/InfiniteCloverTheory.lean) yields unique large-box correlations, reflection positivity and one time evolution on the clover-generated Hilbert space. The approach to infinite volume is exponential for fixed separated products. The [orthogonal complement of all stationary states](Lean/Observables/InfiniteCloverGap.lean) contracts at least as fast as $e^{-\alpha t}$. The stationary space has dimension between one and $d$. [At rank one](docs/continuum/RANK-ONE-ORDERS.md) there is a unique vacuum up to scalars and the order-of-limits conclusion is stronger. At higher rank, [taking time to infinity first](docs/continuum/ORDER.md) requires care about splitting of the lowest band.

A [single normalized heat weight](Lean/Observables/EntropyWeight.lean) suffices to obtain some finite rank. On squares of side $2B_j$ with $s_j/B_j\to0$, suppose that for infinitely many $j$ one state has weight at least a fixed $c>0$ at time $s_j$. The state may depend on $j$. Its contribution to the purity bounds the doubled-time log ratio by $-2\log c$, so one can choose $r$ before applying the [entropy criterion](Lean/Observables/EntropyRank.lean) at aspect $2s_j/B_j$. Establishing such a lower bound at level one remains open.

To obtain a nontrivial mass gap, one must also show that an excitation survives. Under the same scalar estimate, the [three-reading theorem](docs/continuum/ELEMENTARY-SIGNAL.md) makes this equivalent to

$$
C_{22}(2)-C_{22}(4)+C_{01}(2)>0,
\qquad C_{ij}(t)=\mathrm{Re}\langle Q_{ij}(t/2)Q_{ij}(-t/2)\rangle_{\mathrm{plane}}
$$

at a common spatial point, with axis 2 as time. Both the diagonal difference and the mixed reading are nonnegative. Either strict inequality suffices. The conclusion concerns states generated by the clover fields. Completeness in other sectors is a separate question.

### Two approaches to the thermal estimate

**Directly test the uncut partition functions.** On one isotropic schedule let $F_{abc}$ be the logarithm of the integrated partition value on the box with sides $(a,b,c)$ in common units and with a common volume convention. For $k>0$ choose the sufficient ceiling $r=2k$. Define

$$
\gamma=\frac{8F_{111}-F_{222}}7,\qquad
J=F_{111}+3F_{113}+3F_{133}+F_{333}-8F_{222}.
$$

A [sufficient test](Lean/Clover/ShortPass.lean) requires **both** inequalities on arbitrarily fine common meshes at that same level,

$$
e^\gamma\le r+\tfrac18,\qquad J\le 2^{-108}(r+1)^{-9}.
$$

The [precision analysis](docs/clover/PRECISION.md) widens the previous tolerance by $2^{22}$. Even at $k=100$ the resulting direct tolerance is about $5.75\times10^{-54}$. A few floating-point readings cannot certify that hypothesis. The rank ceiling is a choice in a sufficient condition. No level has passed the test. With a [visible trial at the same level](Lean/Clover/ShortReturn.lean) and dilation at least two, the conclusion is [`GapAt k (2*k)`](Lean/FiniteLevel/FiniteWitness.lean).

**Control cancellation along the blocked histories.** The following estimates on the actual laws narrow down where a proof is missing.

* [`Serial.uniform_charts`](Lean/Clover/SerialRun.lean) controls the real and signed corrections on one tracked history through any prescribed finite initial segment. Constants can depend on its length $j$. Taking $j=n$ as the starting depth $n$ diverges is unjustified.
* [Half-turn symmetry](Lean/Clover/StillUniform.lean) removes the linear vacuum source. Under the last-chart hypotheses, [the Haar asymptotic](Lean/Clover/HaarSharp.lean) gives the leading central-box cost $24(D/\theta)^3(\log k)^4$ in the negative log of the integrated modulus relative to the vacuum modulus. This still allows cancellation in the signed integral.
* [Reflection and noise dissipation](docs/clover/REFLECTION.md) control the two-copy moment at the microscopic end and give a depth-independent Poincaré estimate for the actual noise. The deterministic nonlinear prediction step can change the observed paths.
* [The marginal criterion](Lean/Clover/MarginalCriterion.lean) reduces that step to a weighted variation estimate, changing one terminal link at a time in a suitable order. [Equation (6)](docs/clover/SCALAR.md) conditions the signed density on adjacent observations **before** taking absolute values. A signed circuit estimate provides an alternative.

The next analytical task is to bound that one-link change on scales where the finer projected moment is within budget. The [remaining history hypotheses](Lean/Clover/MarginalAfter.lean) also require later chart estimates, the last correction, a count bound and a sufficiently accurate five- or eight-shape comparison at common depths. The direct uncut test would bypass this history analysis. Both routes still need evidence for a surviving excitation.

## 4. Remaining work

1. **Large volume.** At one fixed positive level, prove the scalar thermal estimate in Section 3. The five-box test and the weighted marginal estimate give specific targets.
2. **Vacuum excitation.** Prove a strictly positive contribution to the infinite-volume clover criterion at the same level. The Wilson result uses different observables and fixed small volumes.
3. **Wilson correlations.** Establish uniqueness across refinement sequences, prove or quantify the midpoint identity in Section 2 and determine an absolute single-loop normalization. Extending the construction to larger tori will require estimates uniform in the physical period.
4. **Regulator comparison.** Identify the finite weights, observables and counterterms on both sides and bound the difference. No identification with a different regulator is used here.
5. **Beyond leading order.** Determine a correction or a correlation that probes the non-Abelian interaction independently of the tree-level prediction. Extension to arbitrary short-distance sequences, larger periods or higher levels would require additional estimates. The [proved coefficient](Lean/Matching/ContinuumSignature.lean) uses one family of separations on small fixed cubes at $k=0,\pm1$.

## 5. Verification

### Integrated library checked on 1 January 2027

The [cold build and full verification](docs/continuum/MATCHING-VERIFICATION.md#integrated-library) passed on one Mac using prebuilt external dependencies. We compiled all 13,243 proof modules and the root from source. The axiom audit and batch kernel replay covered 119,324 constant records. LeanChecker also replayed each proof module from its own imports. Independent reproduction on another machine remains open.

The [integrated library](docs/continuum/MATCHING-VERIFICATION.md) includes all 85 modules of the parity proof. The [root](YMCS.lean) reaches [the normalized lattice integral](Lean/Matching/BareRatioCheck.lean#L18), [the continuum observable](Lean/Matching/PhysicalParity.lean#L27) and [the joint sign and coefficient theorem](Lean/Matching/ContinuumSignature.lean#L47). The [named tests](Tests/Results.lean) report their axioms. The [proof guide](docs/continuum/PARITY-PROOF.md#verification-boundary) traces the inputs to each step.

### Earlier verification

The [combined run before library integration](docs/continuum/MATCHING-VERIFICATION.md#combined-tree) at [`1fe2be4`](https://github.com/math-commons/ym-cs/tree/1fe2be4294d99a9ed2d5ab06462ba667cb727e4c) checked 13,158 proof modules plus the root, with 12,413 objects reused. The 85 matching modules were compiled and individually replayed in a separate target at that time.

The [parity extension](docs/continuum/PARITY.md#verification) at the handoff commit `41a4061` added 399 proof modules. The axiom audit and batch kernel replay passed on all 12,667 modules including the root. The [verification record](docs/verification.txt) lists the independent rebuild and 725 isolated replays. The counts below refer to the first release.

The first release contains **12,267 proof modules** and the root module [YMCS.lean](YMCS.lean). The [Lean 4.32.0 build](docs/BUILD.md), axiom audit and batch kernel replay passed for the full library.

* **Proof checks.** The audit and kernel replay covered 108,113 constant records across all 12,268 modules. The audit found only `propext`, `Classical.choice` and `Quot.sound`. Both checks excluded 192 generated partial recursion helpers. The kernel replay checked 55 repeated theorems under fresh names.
* **Selected statements.** The [94 named results](Tests/Results.lean) in the first release passed their axiom checks, including [the joint Wilson theorem](Lean/Signal/WSignedCubes.lean). All [1,360 recorded signatures](Tests/Signatures.lean) matched byte for byte.
* **Build coverage.** We recompiled 326 proof modules and the root, reusing 11,941 cached prerequisites. LeanChecker also replayed each of those 326 modules using its own imports. A separate [rebuild of selected Wilson modules and the root](docs/verification.txt) reproduced every file it compiled byte for byte.
* **Regression tests.** All 158 original continuum scripts passed, including 79 separate replays and 4,255 axiom reports. All 57 Python tests passed. The geometry checks covered 5,192 oriented square words at both reflection parities and 53,517 strip placements.

The first release checks used cached prerequisites and selected isolated replays. The formal results concern the stated regulator and hypotheses. The smooth-background level calculation, the larger-square extension and the spatial mean-square test remain paper arguments.
