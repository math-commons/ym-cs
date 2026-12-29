# YM–CS construction, claims and remaining work

**Local baseline before the regulator comparison · 29 December 2026**

New to this construction? The [introduction](docs/INTRODUCTION.md) explains how the Chern–Simons level enters the lattice weight, which part of OpenAI’s proof we use and why positivity survives the time cut.

The strongest unconditional field result is the **fixed rectangular torus continuum limit** for all separated products of the six clovers, at every integer level. The **bulk pressure** also has an unrestricted large-volume limit after reference subtraction. We have yet to establish infinite-volume clover correlations or a nontrivial physical mass gap for even one fixed positive interacting level.

For **Wilson squares** we obtain subsequential, mean-normalized two-point functions on sufficiently small cubic tori. They come from the uncut integrals. No result yet forces a nonzero connected signal.

[Theorem list](Tests/Results.lean) · [Mathematical notes](docs/INDEX.md) · [Build and replay](docs/BUILD.md) · [Verification record](docs/verification.txt)

## What the construction covers

The regulator uses SU(2) links and heavy Wilson fermions in three Euclidean dimensions. The complex determinant phase stays in the expectation. A [clover](Lean/Regulator/TorusObservables.lean#L46) combines the four oriented plaquettes around a site in a coordinate plane, taking the difference of each holonomy and its inverse and dividing the sum by $8i$. Traces of pairs of the three curvature components give six local fields. A thin Wilson square follows a contour whose physical side stays positive during refinement.

| Question | Status in Lean | Essential restriction |
| --- | --- | --- |
| Does the continuum theory exist on a fixed torus? | [Yes for the partition function and clover products](Lean/Observables/FixedTorusConstruction.lean) | Reference normalization, separated insertions |
| Can time become infinite? | [Yes on each fixed spatial base](Lean/Observables/MarkedCylinder.lean) | The spectral bound can depend on both spatial periods |
| Can all three periods grow? | [Yes for the bulk pressure](Lean/Observables/BulkBoxJoint.lean) | A density limit leaves the finite part of the trace undetermined |
| Do all growing boxes give the same clover correlations? | [Conditional construction](Lean/Observables/InfiniteCloverTheory.lean) | A scalar thermal estimate is missing, with bounded aspect ratio in the general conclusion |
| Is there a positive physical gap? | [Conditional spectral bound](Lean/Observables/InfiniteCloverGap.lean) and [excitation criterion](Lean/Observables/ElementaryScore.lean) | Need both uniform thermal control and a nonzero excited sector |
| Do Wilson two-point functions converge? | [Common subsequence for continuous spatial tests](Lean/Wilson/WilsonSpaceTorusPeriod.lean) | Mean-normalized squares, small fixed cubes, restricted sizes, interior time lags |
| Are individual sharp spatial offsets controlled? | [Quantitative error bound](Lean/Wilson/WilsonSpaceCompactSharp.lean) | Escaping spatial Fourier power can leave a residual error |

## 1. Fixed-volume fields, the cylinder and pressure

**Fixed torus.** For every $g_2>0$, every $k\in\mathbb Z$ and every reference length $R>0$, [`fixed_torus_limit`](Lean/Observables/FixedTorusConstruction.lean) proves [`FixedTorusLimit`](Lean/Regulator/TorusLimit.lean#L185). This includes a positive finite trace, a continuous strictly positive real limit of the reference-normalized partition function, and continuous correlations of any finite list of the six labels at distinct physical points. For spacing $a$, the fields subtract the reference-cube mean and scale by $a^{-3}$. The [field theorem](Lean/Observables/FixedTorusFields.lean) gives uniqueness and compact uniformity. Meshes, periods and marked positions may vary, including through periodic seams. Coincident products and arbitrary local operators lie outside the theorem.

**Infinite time.** At unit coupling, reference length one and nonnegative integer level, each pair of fixed spatial periods $X,Y>0$ gives an [infinite-cylinder theory](Lean/Observables/CylinderTheory.lean). The clover products generate a common strongly continuous Euclidean time evolution with a positive lower bound on excitation energies. This bound can deteriorate as $X,Y$ grow. The orthogonal complement of the stationary states could also be zero. [The joint refinement result](docs/continuum/SIMULTANEOUS.md) specifies which simultaneous time and mesh limits are covered.

**Bulk pressure.** At every integer level the [pressure theorem](docs/continuum/BULK-PRESSURE.md) gives the same finite log density after reference subtraction in both orders of limits and on every simultaneous path with lattice spacing going to zero and all three physical periods going to infinity. The periods may grow independently. This identifies the coefficient of volume in $\log Z$. A term of order one in $\log Z$ disappears when divided by volume, yet that term can determine the number of low-energy states.

## 2. Infinite-volume clovers and the mass gap

### What would suffice

In the unit normalization write $F(T,X,Y)$ for the continuum log partition function. [`ThermalBound.Scalar`](Lean/Continuum/YMCSVolume.lean#L1013) requires a bulk coefficient $p$, some integer $1\le d\le r$ and an exponent $\alpha>0$ such that, for each fixed aspect bound $K$ and all sufficiently large $L$,

$$
\left|\exp(F(T,X,Y)-pTXY)-d\right|\le \mathrm{pref}(d)e^{-\alpha L},
\qquad T,X,Y\in[L,KL].
$$

Under this hypothesis, [`construct`](Lean/Observables/InfiniteCloverTheory.lean) yields unique large-box correlations, reflection positivity and one time evolution on the clover-generated Hilbert space. The approach to infinite volume is exponential for fixed separated products. The [orthogonal complement of all stationary states](Lean/Observables/InfiniteCloverGap.lean) contracts at least as fast as $e^{-\alpha t}$. The stationary space has dimension between one and $d$. [At rank one](docs/continuum/RANK-ONE-ORDERS.md) there is a unique vacuum up to scalars and the order-of-limits conclusion is stronger. At higher rank, [taking time to infinity first](docs/continuum/ORDER.md) requires care about splitting of the lowest band.

To obtain a nontrivial mass gap, one must also show that an excitation survives. Under the same scalar estimate, the [three-reading theorem](docs/continuum/ELEMENTARY-SIGNAL.md) makes this equivalent to

$$
C_{22}(2)-C_{22}(4)+C_{01}(2)>0,
\qquad C_{ij}(t)=\operatorname{Re}\langle Q_{ij}(t/2)Q_{ij}(-t/2)\rangle_{\rm plane}
$$

at a common spatial point, with axis 2 as time. Both the diagonal difference and the mixed reading are nonnegative. Either strict inequality suffices. The conclusion concerns states generated by the clover fields. Completeness in other sectors is a separate question.

### Two ways to approach the missing estimate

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

## 3. Wilson square correlations

### What is proved

At each nonnegative integer level $k$, [the fixed-level result](Lean/Wilson/WilsonCubicPeriod.lean) supplies an odd dilation $\ell\ge32$ and a size threshold $0<t_*\le1$. For each $0<\theta<1$ one can choose an integer $h\ge1$ and a positive upper bound on the physical cubic period $z$. Fix $z$ in that range. The mesh counts are $10h\ell^n$ in each direction and the fine coupling in the Wilson convention is $10h\ell^n/z$. A label $s$ with $0<s\le t_*$ gives a limiting physical side $sz/10$.

For spatial fundamental square traces $W_p,W_q$ the centered quantity at displacement $v$ and time lag $u$ is

$$
K_n^{pq}(v,u)=
\frac{\langle W_p(v,u)W_q(0,0)\rangle_n}
{\langle W_p\rangle_n\langle W_q\rangle_n}-1.
$$

The expectations use the original uncut integrals. [The common history](Lean/Wilson/WilsonJoint.lean) accounts for both a rejected transition and an accepted output that misses the chart. For each eligible label the denominator is nonzero at sufficiently fine mesh. This normalization cancels a multiplicative scale for each individual loop.

* [The common extraction](Lean/Wilson/WilsonSpaceTorusPeriod.lean) works for countably many side parameters, all continuous spatial tests and all interior time lags, independently of time rounding. One can [retain the sharp origin](Lean/Wilson/WilsonSpaceLossPeriod.lean) in the same extraction. The [anchor version](Lean/Wilson/WilsonPlaceMatrix.lean) also handles prescribed countable sequences of placements.
* The [thermal reconstruction](docs/wilson/WILSON.md) gives matrix-valued positive spectral measures and commuting real-time and continuous spatial translations on the corresponding continuous-test space. The thermal spectral variable represents differences of energies. Uniqueness of a measure for a specified limiting profile leaves open whether two subsequences give the same profile.
* [The loss identity](Lean/Wilson/WilsonSpaceLossIdentity.lean) equates the squared norm orthogonal to the continuous-test space with Fourier power escaping every bounded spatial frequency band in an iterated limit. The [uniform sharp-pair error](Lean/Wilson/WilsonSpaceCompactSharp.lean) is bounded asymptotically by the product of the two remainder norms, uniformly on compact interior time sets. [Identical labels at equal dates and zero displacement](Lean/Wilson/WilsonSpaceCompactAttain.lean) attain the bound.

A zero connected limit is possible under the present estimates. Separate work is required for absolute renormalization, full-sequence convergence, general sharp placements, larger volumes, arbitrary contours and higher joint loop products. Nothing here identifies a positive vacuum mass gap from the thermal generator.

### Where the paper arguments begin

| Argument | Checked input | Remaining work |
| --- | --- | --- |
| [Separated spatial projections](docs/wilson/SEPARATION.md) | [Eleven abstract strip modules](Lean/Separation/) including [limit identification](Lean/Separation/WindowIdentify.lean) | Instantiate the strip hypotheses for the normalized square contours. Verify both reflection parities, lower-corner placements and the time-average bound on the reflected diagonal. |
| [Larger squares](docs/wilson/FLAT.md) | The smaller interval $0<s\le t_*$ above | Review the local minimizing-branch comparison on flat fields and formalize the continuation of the final marked word. The proposed extension through $z/2$, including $z/8$, is outside the checked range. |
| [Spatial mean square](docs/wilson/MOMENTUM.md) | Exact escaped total Fourier power | Review the criterion involving the largest escaped single-mode power. Prove the relevant tail estimate for the interacting law. |

A concrete test for nontriviality is to bound a change between two interior time lags strictly away from zero for one fixed physical Fourier mode on the selected sequence. General sharp convergence also calls for control of escaping power. The signed circuits in the clover argument involve many correlated transports with increasing degree. Bounds for pairs of spatial squares alone do not supply that estimate.

## 4. Suggested order of work

1. **Clover construction.** Fix one level and one consistent family of meshes. Attempt the one-link marginal inequality or the direct five-box bound. Keep the level fixed through the fine-mesh limit and record which constants depend on the history length.
2. **Clover gap.** At that same level, target one strictly positive contribution to the three-reading criterion. This can proceed alongside the thermal estimate.
3. **Wilson pairs.** First formalize the separated-offset application and look for a visible low Fourier mode. Address uniqueness across refinements and absolute normalization as separate questions.
4. **Any later comparison.** State the two finite weights, observables and normalization conventions explicitly. Transferring a theorem between regulators requires a proved identification or controlled error estimate. This baseline assumes neither.

## 5. Verification of this baseline

The assembled build passed on Lean 4.32.0. The first check compiled 85 modules from source and reused 11,930 objects. A separate check recompiled 54 more modules against retained dependencies. The combined library contains 12,014 proof modules plus the root. A cold rebuild of every source file remains an independent reproducibility check.

* **Kernel and axioms.** Starting from the external libraries, Lean replay accepted 106,456 project constant records across all 12,015 modules, including 55 repeated theorem records checked under fresh names. The axiom audit found only `propext`, `Classical.choice` and `Quot.sound` in the checked records. Both passes excluded 188 generated partial recursion helpers.
* **Import contexts and statements.** LeanChecker replayed 73 selected modules in their own import contexts. All 158 original continuum test scripts passed, including 79 separate replays and 4,255 axiom reports. The [joint theorem checks](Tests/Results.lean) covered 16 declarations. The [1,360 printed extension signatures](Tests/Signatures.lean) matched the earlier clean builds byte for byte.
* **Finite checks.** All 57 Python tests passed. The contour geometry checks covered 5,192 oriented square words at both reflection parities and 53,517 strip placements. These tests check finite conventions. They provide no interacting bound.

The [verification record](docs/verification.txt) lists the freshly compiled and individually replayed modules. The [build guide](docs/BUILD.md) explains dependency pins, source integrity and how batch replay differs from isolated replay. The checks certify formal statements with their displayed hypotheses. The three paper applications above remain subject to review.
