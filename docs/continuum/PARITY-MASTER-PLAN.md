# Master plan for the level-one parity test

**Historical plan · 30 December 2026**

**Original Lean target.** Prove in Lean that one separated two-point function in the constructed SU(2) theory has a strictly negative imaginary part at $k=1$. Pure Yang–Mills gives zero at every positive coupling. The [sign criterion](../../Lean/Observables/ParityLagSign.lean#L42) is proved. Its essential input, `Grid.lagComparison` on arbitrarily fine meshes, is open.

**Current result.** The [paper proof](PARITY-PROOF.md) and [Lean theorem](../../Lean/Matching/PhysicalParity.lean) establish the sign and leading coefficient on short-distance sequences of small cubes. The proof uses the [fixed-cube comparison](FIELD-MATCHING.md). It bypasses the original `lagComparison` route. The tasks and estimates below describe the original strategy as of 30 December.

**Start here.** Read [the verification table](PARITY-PROOF.md#verification-boundary) and [fixed_cube_coefficient](../../Lean/Matching/ContinuumSignature.lean). The [proof of the strict signs](../../Lean/Matching/ContinuumParity.lean) is independent of the [numerical calculation](../../Lean/Matching/CenteredValue.lean).

[Exact target](#the-exact-target) · [Power count](#error-budget) · [Free calculation](#2-match-the-actual-wilson-quadratic-form-to-the-finite-model) · [Interacting estimate](#3-bound-the-interacting-correction-on-the-same-history) · [External results](#which-external-results-to-use)

## The exact target

Write $g=g_3^2>0$, $\beta=4/(ag)$ and $z=gd/4$. Use a cube of side $L$ as both measurement volume and subtraction reference. Axis 2 is Euclidean time. With $0<t<1/4$ put the diagonal clover first, the shear second, at equal spatial positions. With the [project normalization](../INTRODUCTION.md#the-six-local-fields-and-their-normalization),

```math
d=2tL,\qquad
C_k(d)=\langle Q_{00}(tL e_2)\,Q_{01}((1-t)L e_2)\rangle_k,\qquad
P_k(d)=\mathrm{Im}\,C_k(d).
```

The orientation through the periodic seam fixes the sign. The shear mean vanishes. [`ParityClover.Signal`](../../Lean/Observables/ParityClover.lean#L154) gives the opposite sign at $k=-1$, distinction from $k=0$ even after changing the pure coupling, and strictly positive diagonal and shear autocorrelations. One $d>0$ with $P_1(d)<0$ suffices. This would establish level dependence for these fields on a finite torus. Questions about the infrared level, infinite volume, universality and the mass gap would remain.

**Why the extra work?** The [fixed-torus theorem](FIXED-TORUS.md) already gives all separated products of six quadratic curvature fields. The [Wilson square results](../../REPORT.md) establish activity even at level zero. Neither determines this sign. A generic even pair is expected to be of order $d^{-6}$. The first odd term in $d^6 C_1$ is expected at order $gd$. An $o(1)$ Gaussian comparison for the scaled pair can lose the whole signal.

### The shortest sufficient inequality

Use [`Grid.lagComparison`](../../Lean/Observables/ParityLagSign.lean#L22-L40) in namespace `YMCS.Torus.ParityClover.Grid`. In the [geometric family](../../Lean/Observables/ParityPhysicalGrid.lean#L21-L23),

```math
m=v\ell^u,\quad t=\frac{1}{16m},\quad
j=\ell^w-1,\quad n=2(j+1),\quad N=8mn,\quad
d=\frac L{8m},\quad a=\frac L N=\frac d n .
```

Let $S_{b,b}$ be the sum of [`Aligned.lagCoeff`](../../Lean/Observables/ParityLagScale.lean) over $2b$ scales, retaining $b$ preceding source increments at each. It **already includes division by $d$**. The proved [Gaussian bound](../../Lean/Observables/ParitySurvival.lean#L19-L38) is $M_{m,j}\le-2\eta_g$, where `Grid.model` gives $M_{m,j}$ and `Grid.reserve g` gives $\eta_g>0$. Prove the one-sided estimate

```math
S_{b,b}\ \le\ M_{m,j}+\eta_g .
```

Apply [`Grid.fixed_history_test`](../../Lean/Observables/ParityLagSign.lean#L42). For positive flow parameter and $g$, take the supplied blocking factor $\ell\ge32$, scheme and rule. Choose a sufficiently large $b$, then small positive $L$, then large $v$ and the supplied controls. Choose one sufficiently large $u$ and **hold it fixed**. Exhibit an aligned history, path, readings, expansions and views for arbitrarily large $w$ with $b\le u$ and $2b\le w$. The witnesses may depend on $w$. This yields $d^5P_1(d)<-\eta_g/2$. One lattice size or a trajectory with fixed separation in lattice units cannot do this.

## What Lean already establishes

| Result | Where to resume |
| --- | --- |
| Symmetry, exact signed numerator, positive denominator | [ParityClover](../../Lean/Observables/ParityClover.lean) and [ParityIntegral](../../Lean/Observables/ParityIntegral.lean#L73). The imaginary part uses $\mathrm{Im}\det D_W$ and the product of the two bare $Y$ fields, divided after integration by $a^6 Z_1$. |
| Cutoffs and the bare Wilson response | [Parity test](PARITY.md) and [cluster expansion](CLUSTER-REMAINDER.md). The signed small-plaquette cutoff has a vanishing normalized cost. [SlopeSign](../../Lean/FiniteLevel/SlopeSign.lean) gives $s>0$. [ParityGaussian](../../Lean/FiniteLevel/ParityGaussian.lean) gives $M=6EB$ for the centered comparison multiplier. [Grid.regulator_limit](../../Lean/Observables/ParityRegulatorMatch.lean) now gives the corresponding mesh-limit comparison for the full Wilson Hessian. |
| Interacting first step | [`initial_wilson`](../../Lean/Observables/ParityWilsonLayer.lean#L40) separates the Wilson third cumulant and a quartic and drift contribution. The bounds in this branch allow both at the same order. [`first_exact`](../../Lean/FiniteLevel/JetLawTrace.lean#L51) identifies the centered field on reentry. |
| After the remaining integrations | [`integrated_first`](../../Lean/Observables/ParityFirstResult.lean#L25) shows the direct first covariance at identity and the normalized expectation of its centered field decay faster than every inverse power of the first output coupling at fixed $d$. The expectation of the **product** of conditional means carries the limit. Later covariances still matter. [Moving separations](FIRST-COARSE-LIMIT.md) are handled in a separately checked example. |
| Propagation and truncation | [`Aligned.lag_error`](../../Lean/Observables/ParityLagScale.lean) gives an error of order $d+d^2+\ell^{-b}+\ell^{-p}$ with $p$ prior increments. [`finite_history`](../../Lean/Observables/ParityLagLimit.lean#L52) takes $p=b$. Earlier integrations still determine the effective laws. Integral dimension may grow with refinement. |

## Which witnesses exist

With the controls supplied by [`finite_history`](../../Lean/Observables/ParityLagLimit.lean#L52), take any sufficiently large fixed $u$. For **every sufficiently large $w$**, [`lagAccurate`](../../Lean/Observables/ParityLagLimit.lean#L21-L28) supplies $b\le u$, $b\le w$, $2b\le w$ and the following witnesses. Its continuum error bound holds for every choice of them.

| Witness in `lagComparison` | Checked construction | Role in the proposed comparison |
| --- | --- | --- |
| Aligned history $A$ | [`fullFamily.aligned`](../../Lean/Observables/ParityShadeRun.lean#L34) for $u+w>0$ | Fix the actual scales and terminal law. |
| Path $t$ | [`A.path_exists`](../../Lean/Observables/ParitySplitScale.lean#L39) for each $A$ | Use its lifts for both laws. |
| Readings $q$ | [`t.readings`](../../Lean/FiniteLevel/JetSplitHistory.lean#L38) | Select representatives with the two extra source identities below. |
| Expansions $c$ | [`t.expansions`](../../Lean/FiniteLevel/JetRelayRead.lean#L31) | Match the prefixes of the connected field and each mark. |
| Views $V$ | [`t.has_views b`](../../Lean/FiniteLevel/JetLagViews.lean#L57) | Compare their three contractions on the same history. |

The [assembly](../../Lean/Observables/ParityLagLimit.lean#L43-L44) leaves just the inequality in `lagComparison`. Our method adds a selection problem for $q$. [`Aligned.independent`](../../Lean/Observables/ParityLagLocal.lean#L41) permits changing data outside the required windows. It gives no uniqueness for different readings within those windows.

## Power count and first proof task

**First deliverable.** Determine whether the same signed source series at each retained step represents the response as the classical prefactor varies. The concrete test is to strengthen [`ExactSource`](../../Lean/Observables/ActualSource.lean#L69-L81) by putting [`Axial.Represents`](../../Lean/Regulator/AxialAtRest.lean#L98) and `Axial.even` on the very same existential witness $G$. Try the initial step and the first inherited law before undertaking the full iteration. The [free Wilson Hessian calculation](#2-match-the-actual-wilson-quadratic-form-to-the-finite-model) can proceed independently.

### Why the two residual terms can vanish

The word “quartic” hides two different orders. With the low coordinates zero, the grade is the high-field degree minus a surplus of zero or two. The inverse-square classical prefactor gives surplus two. [`Response.fourth`](../../Lean/FiniteLevel/JetQuarticBulk.lean#L20) selects degree four **at grade two**. An ordinary determinant quartic is regular, of grade four. It does not enter this row.

**Conditional argument.** In the source series, separate regular terms from those carrying the classical prefactor. Reversibility eliminates the regular linear term. If a common series represents the response for varying prefactors, [`match_weight`](../../Lean/Regulator/AxialEquality.lean#L84) shows that changing the prefactor changes the log by a real term near zero, using continuity to fix the log branch. Restrict to a high-field ray and compare the cubic and quartic coefficients of this difference. Both are real. Consequently the imaginary first grade (drift) and the imaginary grade-two quartic vanish separately. This argument would remove the two residual terms **before** averaging.

**What to prove next**

1. In [`paid_source`](../../Lean/Observables/ActualPaid.lean#L80-L113) retain the joined source before `keep_source` hides it. Check the hypotheses of [`read_pair`](../../Lean/Regulator/AxialAtRest.lean#L103) for its three feeds, including `frameAt`, `ReadsPoint S 0 0` and vanishing centered rows. Verify `join_once` with the inserted history.
2. Use the solved frame and history invariance for [`Axial.reverse`](../../Lean/Regulator/AxialEven.lean#L81). Carry the stronger source through [the move](../../Lean/Observables/ActualMove.lean#L83) to [each retained step](../../Lean/FiniteLevel/JetPairLayer.lean#L26-L54). If any identity fails, identify that channel and bound its leading contribution before spending the sign margin.
3. Use the shared density for both [real resolutions](../../Lean/FiniteLevel/JetSplitTerms.lean#L43-L49). Choose readings on the whole band and apply [`last_formula`](../../Lean/FiniteLevel/JetLagLocal.lean). The target is the sampled quadratic response and three transported probes, divided by $d$ and summed.

### Error budget

Use $x=gd$, $h=a/d$, $\rho=d/L$ and $\delta=\ell^{-b}$. Sizes below are **relative to $g$ in the scaled response**. The signal is of order one in these units. Let $S_G$ denote the proposed Gaussian sum with the same band, prefix length, lifts and centering. The two matching budgets are for

```math
S_{b,b}-M_{m,j} =
\underbrace{(S_{b,b}-S_G)+(S_G-G_W)}_{\text{Section 3}}
+\underbrace{(G_W-M_{m,j})}_{\text{Section 2}} .
```

The estimates in the second column are targets. Each comparison must be uniform in refinement $w$ after the earlier choices. The subscript $b$ allows dependence on the fixed width. Any coefficient multiplying $\delta$ alone needs a bound with product tending to zero as $b$ grows.

| Contribution | Expected size or target | Current bound or identity | Gap |
| --- | --- | --- | --- |
| $G_W-M_{m,j}$ | $o(1)$ as $h\to0$ at fixed geometry, or within its budget | Positive bare slope and a negative centered model | Full displaced Wilson symbol, sign, high-frequency sum |
| Grade-one drift, grade-two quartic | Exactly zero on physical sources | General estimates allow $O(1)$. | Select those sources on every retained step. |
| Quadratic phase with the real connected field and two real marks | $O(1)$ leading. Aim for $O_b(x)$ in the matched difference on nonzero modes. | [Row measurement error](../../Lean/Observables/ParityFlowRow.lean#L56) at most $(34/3)C(t/r)^4$ in the source parameters | Compare the actual kernel, lifts and real contractions to the Gaussian ones. Measurement error alone does not compare laws. |
| Transported connected mean, right and left single-mark pairings | Allow $O(1)$ each. Seek $O_b(x)$ after subtracting the corresponding Gaussian terms together. | [Prefix identities](../../Lean/FiniteLevel/JetLagLocal.lean) and truncation | Match inherited terms through a second step and sum the signed defects. |
| Gaussian tails and terminal term $S_G-G_W$ | $O(\delta)+O_b(\rho^\alpha)$ for some $\alpha>0$ | Interacting truncation only | Prove the Gaussian tail and boundary estimates in the same coordinates. |
| Harmonic background and centre sectors | Seek $o(1)$ with $\rho$ and $gL$, plus a winding error | No matching estimate here | Control the normalized conditional integral near flat directions. |
| Changes of cutoff, packet and denominator | $o(1)$ or an explicit share of the reserve | [Existing cutoff and propagation bounds](PROPAGATION.md#two-geometric-errors) for their specified laws | Price each additional change of law once, including its normalization. |

At a scale with spacing $a_i$ comparable to $d$, a cubic vertex costs heuristically $(g a_i)^{1/2}$ relative to the corresponding quadratic one. A single extra odd-degree vertex against even polynomials vanishes in a centered Gaussian. Two such vertices, or a regular quartic correction relative to a quadratic, suggest $O_b(x)$. This count requires proving centering, the absence of lower-order mixing and uniform control of the remainder. A weaker bound tending to zero in the allowed order of limits would suffice.

For the **bare** determinant, try to prove a lattice Ward identity, uniform analyticity from the Wilson gap, and a derivative expansion after subtracting the Chern–Simons vertex. One extra momentum at scale $1/d$ gives $h$, two give $h^2$. Prove the actual order with midpoint phases and contact terms included. A local Taylor estimate needs a separate high-frequency bound. For an inherited vertex $a_i/d$ may be of order one. Its leading piece must be transported and matched, even when the bare irrelevant operators vanish.

**Separate truncation allowance.** [`Aligned.lag_error`](../../Lean/Observables/ParityLagScale.lean#L22-L44) bounds the difference of the scaled finite-lattice result and $S_{b,b}$, in the original units, by

```math
4 C_{\mathrm{split}}(g/4)^2 d+
(P_{\mathrm{rough}}+1+4 C_{\mathrm{probe}})(g/4)^3d^2+
(C_{\mathrm{out}}+C_{\mathrm{all}})\delta(g/4).
```

Here the constants abbreviate the corresponding Lean costs. With mesh convergence, `lagAccurate` makes the continuum discrepancy smaller than $\eta_g/2$. This allowance is separate from the $\eta_g$ for matching the retained sum to $M_{m,j}$. No term in the table is paid twice.

## Gaussian calculation for the retained band

**Supporting identity.** Prove the law of total cumulance for the three real insertions in the finite Gaussian comparison, then verify it across two consecutive integrations. Start with [`Response.cov` and `Response.third`](../../Lean/FiniteLevel/JetOddResponse.lean#L25-L31), [`Route.split_average`](../../Lean/FiniteLevel/SchurStaged.lean#L44) and [`Route.curvature_law`](../../Lean/FiniteLevel/SchurRouteLaw.lean#L33). A possible new module is `Lean/FiniteLevel/ParityThirdTower.lean`. Check existing declarations before adding it.

Let $X,Y$ be the two quadratic clover parts and $H$ the quadratic Taylor coefficient of the imaginary log of the Wilson determinant weight, including the factor $1/2$ if extracted from the Hessian. Introduce three formal sources and take the coefficient of $pqr$ in $\log E[\exp(pX+qY+rH)]$. The source for $H$ is bookkeeping at fixed physical level $k=1$. No analytic continuation of the level is needed.

Given the coarse variable $V$, write $\bar A=E[A\mid V]$, $c_{AB}=\mathrm{Cov}(A,B\mid V)$ and $\kappa_V$ for the conditional third cumulant. All outer averages and covariances below are in the coarse law.

```math
\begin{aligned}
\kappa(X,Y,H)={}&E[\kappa_V(X,Y,H)]+\kappa(\bar X,\bar Y,\bar H)\\
&+\mathrm{Cov}(\bar X,c_{YH})+\mathrm{Cov}(\bar Y,c_{XH})
 +\mathrm{Cov}(\bar H,c_{XY}).
\end{aligned}
```

1. Expand both sides using normalized moments. Prove the algebraic equality first, then supply the product integrability and the Gaussian disintegration. Use bilinear covariance. Carry the constant removed at each identity configuration exactly once.
2. On a two-step Gaussian history compare consecutive application with direct integration. Check that a constant $H$ gives zero, and that the formula is invariant under swapping the first two arguments with their positions.
3. Match the terms to [the existing split](../../Lean/FiniteLevel/JetSplitTerms.lean) and [the density decomposition](../../Lean/Observables/ParityFlowDensity.lean). Write down every unmatched term. Prove the correspondence term by term or after regrouping. A shared count of five terms is insufficient.

**Checkpoint.** Obtain a checked equality for the same normalized Gaussian integral in the two descriptions. Then identify exactly where the signed interacting step departs from it. [Brillinger’s conditioning formula](https://www.ism.ac.jp/editsec/aism/pdf/021_1_0215.pdf) gives the algebraic pattern. The probability version alone cannot justify disintegration or norm bounds for the complex law.

## From the Gaussian identity to the interacting sign

### 1. Identify the leading coefficient before taking absolute values

As a cross-check, expand the **entire bare numerator** at the trivial field. For the Taylor count remove the explicit $\beta$ from each $Y$ and use $U=\exp(\lambda A)$ with $\lambda=\beta^{-1/2}$. Each stripped clover starts at quadratic order. The free determinant is real and the linear term drops out by the color trace. The proposed first possible term, after dividing out the free determinant, is

```math
\lambda^6 X(A)\,Y(A)\,H(A).
```

Verify these statements for the exact regulator and restore both powers of $\beta$, $a^{-6}$ and the normalized partition factor. This is a degree count at the trivial field. It gives neither nonvanishing nor a uniform asymptotic expansion. Derive the connected subtraction explicitly using shear symmetry and the normalized denominator. In particular, justify every replacement of a raw Gaussian moment by a cumulant.

Use the ordinary shear autocorrelation as a normalization check on the same free law. For the mixed pair the Gaussian term without $H$ vanishes. Check every label that can mix into either insertion at lower orders. A vanishing $00,01$ pair alone does not exclude lower-order diagonal terms entering through mixing.

### 2. Match the actual Wilson quadratic form to the finite model

With $X,Y$ the coefficients of $\lambda^2$ in the two $Y_{ij}/\beta$ and $H$ the coefficient of $\lambda^2$ in the imaginary log determinant, test the following candidate on the nonzero-mode periodic Maxwell curl law $G$ using the same link coordinates as the expansion.

```math
G_W=\frac{d^5\beta^2\lambda^6}{a^6}\,\kappa_G(X,Y,H)
    =\frac{g n^5}{4}\,\kappa_G(X,Y,H).
```

The prefactor follows from $d=na$. The identification of this expression with the leading interacting response is open. A finite-dimensional check after whitening the real Gaussian is $\kappa_G=8\,\mathrm{tr}(ABC)$ for quadratic forms with real symmetric matrices $A,B,C$ in standard normal coordinates. Verify the matrix convention against the two clover definitions before using the factor eight.

* Connect the [first high-field quadratic form](../../Lean/Observables/ParityWilsonForm.lean) to the full bare Wilson Hessian and derive the finite momentum multiplier. The high-field restriction alone cannot reconstruct all low modes. Verify the link midpoint phases, sign of the log weight, color factor three, two cross pairings, zero modes and harmonic directions. [`Route.curvature_law`](../../Lean/FiniteLevel/SchurRouteLaw.lean) identifies curls. A potential in $H$ needs a separate gauge or transversality argument.
* Compare the contraction with [the centered derivative model](../../Lean/FiniteLevel/ParityTransport.lean). The small-momentum [slope calculation](../../Lean/FiniteLevel/ParityMomentum.lean) does not control the whole momentum sum. Bound the displaced filters and high frequencies after contraction. Keep the normalization of [`Odd.six`](../../Lean/FiniteLevel/ParityGaussian.lean).
* **Milestone.** On the target grids prove $G_W-M_{m,j}\le\eta_g/2$, or another explicitly budgeted share of $\eta_g$. Check the sign by reversing $k$ and recover zero at $k=0$. For a diagnostic, the local `line_check.py` record at $N=128$, $n=16$ gives a relative discrepancy of about $3.57\times10^{-5}$ between the vacuum Wilson and centered Gaussian predictions assuming $s=1/\pi$. This comparison changes sign on smaller grids and contains no interacting data.

### 3. Bound the interacting correction on the same history

Aim for $S_{b,b}-G_W\le\eta_g/2$. Use the [error budget](#error-budget) above. Keep a one-sided combined estimate whenever splitting absolute values loses a cancellation.

1. **Choose sources and fix the Gaussian subtraction.** Discharge the [source selection](#why-the-two-residual-terms-can-vanish) and define $S_G$ by the same linearized lifts, prefix lengths, identity subtractions and band indices. Use the [conditioning calculation](#gaussian-calculation-for-the-retained-band) to bound $S_G-G_W$, including the terminal conditional cumulant. Check whether $H$ descends to the curl law.
2. **Match the rows.** For each retained step write its main contraction as $K_i:J_i$, using the effective quadratic phase and the real susceptibility. Subtract its Gaussian counterpart by pairing $K_i-K_i^G$ with $J_i$ and $K_i^G$ with $J_i-J_i^G$. [Weighted stability](../../Lean/Observables/ParityProfileStability.lean#L38) prices the first term by $\sum_{p,c}B_{pc}R_p/d$ per step for row errors $R_p$ and dual bounds $B_{pc}$. Supply a Gaussian [candidate](../../Lean/Observables/ParityProfileCandidate.lean), use [the readings](../../Lean/Observables/ParityFlowRead.lean) and check [`row_reduction`](PROPAGATION.md#two-checked-examples). Bound the second term separately. A control only on $K_i$ leaves the real susceptibility unmatched.
3. **Test two successive interacting steps.** Start with the exact first connected field and both transported means. At reentry subtract the Gaussian connected mean and the two corresponding pairings against the opposite real mark. Verify the cancellation of every order-one difference, including the normalization of the inherited law. Derive a summable estimate for the remaining defects before iterating. If a leading defect survives, compute its projection on the odd quadratic vertex and revise the candidate coefficient. Do not discard it by a truncation estimate.
4. **Close the uniform estimate.** Sum over the retained band, include earlier scales through the incoming laws, price reentry, clipping and rejected configurations and prove the needed signed denominator bounds. Track constants in $b,L,v,u,w$ in the [required order](#the-shortest-sufficient-inequality). A bound growing with $w$ at fixed separation cannot close the argument.

#### Constant modes and centre sectors

Use the periodic Maxwell comparison for **nonzero-mode curls**. Its covariance assigns no Gaussian law to a constant connection. Condition on a gauge-fixed harmonic background $A_0$, separate any additional soft modes, and integrate with the normalized interacting weight. For $U=L A_0$ the classical action has schematic size $\sum_{i<j}\Vert[U_i,U_j]\Vert^2/(gL)$. The scale $(gL)^{1/4}$ from quartic confinement away from flat directions gives no moment bound along the commuting valley.

There are eight central holonomy triples $(\pm I,\pm I,\pm I)$ in this family of flat connections. Cover the commuting valley, including neighborhoods with enhanced stabilizers. Prove that the local comparison is uniform in the background or integrate its explicit dependence. A change of centre can be detected by winding terms of the heavy fundamental determinant. An exponentially small relative change $O(e^{-cL/a})$ requires a uniform gap, winding estimates and control after division by the signed partition function. Do not assume equal weights.

As a paper target, if the linear insertion in $dA_0$ cancels by symmetry and the relevant second moment of $U$ is $O((gL)^{1/2})$, the relative correction is $O((gL)^{1/2}\rho^2)$. Generic flat holonomies can be of order one. An $O(\rho^2)$ bound with uniform constants would already help. Check the flat-direction tails and the soft-mode denominator before using either estimate. Only assign a term to the $\delta$ tail if its scale support and bound have been proved.

**Finish.** Supply the witnesses to `lagComparison` and discharge the premise in `fixed_history_test`. Export a theorem concluding `Signal` for the constructed fields with no matching hypothesis left. A direct signed integral estimate could instead use [`Grid.survival`](../../Lean/Observables/ParitySurvival.lean#L40-L56) via the restricted pair.

### 4. Stronger follow-up if the estimates permit it

[`Comparison.scaled_limit`](../../Lean/Observables/ParityResponse.lean#L49-L100) gives a conditional value. Along the chosen sequence take the mesh limit first at each fixed $d$, then $d\downarrow0$. The targets are

```math
E\longrightarrow-\frac{1}{4\pi},\qquad
B\longrightarrow\frac{gs}{16\pi},\qquad
d^5P_1(d)\longrightarrow-\frac{3gs}{32\pi^2}.
```

In this theorem the sequence index labels separations, unlike the grid index $j$ above. The comparison requires the two line limits and $|d^6P_{1,a}-6dEB|\le d\,r(d)$ with $r(d)\to0$ on arbitrarily fine meshes. Only positivity of $s$ is needed for the sign. The value $s=1/\pi$ uses the separate [smooth-background degree argument](LEVEL.md) and remains an additional identification. A perturbative matching theorem for more fields or orders is a later project.

**Normalization check.** In these scaled conventions the predicted magnitude ratio of the odd and even lines is $|dB/E|\sim (gs/4)d$. At $s=1/\pi$ this gives the expected level-one coefficient $g_3^2/(4\pi)$. This checks the dimensions and relative factor. It does not determine the regulator sign or prove a spectral mass. The first insertion of $\mathrm{Im}\log\det D_W$ scales linearly with fixed integer $k$. Extending the sign proof to each $k>0$ would require tracking the $k$-dependent tolerances, determinant estimates and history controls. The current criterion specializes to $k=1$.

## Which external results to use

### lgt-ym for the first coefficient

Review pin `4f2d08f8d`, Lean 4.36. The [all-orders comparison](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/GaugeField/LatticeSeriesContinuum.lean#L13-L35) relates formal four-dimensional lattice and Landau series up to finite renormalization. [Passing to physical correlations](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/GaugeField/QuantumYangMillsTheory/CutoffShortDistance.lean#L130-L166) requires uniform bounds on the cutoff family. The [test-function criterion](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/GaugeField/QuantumYangMillsTheory/ExpansionFromTests.lean#L65-L86) assumes Euclidean axioms and kernel hypotheses. The following lower-level results have more direct uses.

| Source | Use and limitation |
| --- | --- |
| [BoxLowestOrder](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/GaugeField/BoxLowestOrder.lean#L115-L134) and [LatticePairLeading](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/GaugeField/LatticePairLeading.lean#L259-L290) | Identify the first possible coefficient as a Gaussian expectation or covariance. The positive Wilson box has free boundary. The periodic determinant depends on wrapping links. Adapt the argument and supply uniform estimates before exchanging limits. |
| [ConnectedPairLeading](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/Renormalization/ConnectedPairLeading.lean#L120-L130) | The leading coefficient survives coupling substitution tangent to the identity and field mixing with identity constant term **if all relevant mixed pairs vanish at lower orders**. Check the hypothesis in the odd sector. |
| [LatticePairScaling](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/GaugeField/LatticePairScaling.lean#L180-L210) | Applies in dimensions at least three to the stated bare coefficient with a homogeneous contraction. It takes box size to infinity first. Our fixed physical torus and odd insertion require additional work. |
| [MasslessLatticeScaling](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/ToOSforGFF/Covariance/MasslessLatticeScaling.lean#L39-L48) and [PeriodicGreenLocal](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/ToOSforGFF/Covariance/PeriodicGreenLocal.lean) | First and second differences on the infinite lattice give candidate odd and even lines. The continuum periodic Green function differs locally from the free-space one by a smooth term. Bridge the finite periodic mesh explicitly. |

A possible bridge is to periodize **third differences** first. The [decay estimate](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/ToGibbsMeasure/Mathlib/Analysis/Fourier/AddCircleMulti/LatticeGreen.lean#L214-L221) gives fourth-power decay in three dimensions, sufficient for summability. Check continuity at zero momentum and the Fourier convention in [the aliasing identity](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/EuclideanQFT/ToGibbsMeasure/Mathlib/Analysis/Fourier/AddCircleMulti/GreenKernelAliasing.lean#L128-L132). Recover lower differences using cubic symmetry and the lattice Poisson equation with the constant mode removed. This is a proposal.

**Port estimate.** The pinned repository uses [Apache 2.0](https://github.com/or4nge19/lgt-ym/blob/4f2d08f8de0da68eb7954b2c3fcd934b1c880be2/LICENSE). Preserve applicable notices and identify changes in any adapted source. Plan for one or two local helper modules for the leading-coefficient algebra, then roughly three to six for Fourier conventions, periodization and recovering lower differences **if** the local libraries supply the decay estimates. First port one third-difference identity to Lean 4.32 and inventory its dependencies before committing to that range. A new decay proof, the Wilson symbol and the signed interacting estimate are separate research tasks outside this estimate. The free calculation also admits a direct finite Fourier approach using the local lattice library.

### OpenAI for matching through RG

Use the [pinned 4D construction](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Matching/Solution.lean) as a model for controlling the **exact** normalized family against finite perturbative sums. [`uniformOnCompact`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/Correlations.lean#L39-L48) concerns its own measured coupling and field frame. Its vacuum phases differ from the complex determinant phase here.

Consult [MarkerAlgebra](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/WilsonCoeffUV/Marked/Step/MarkerAlgebra.lean), [`logPDE`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/WilsonCoeffUV/Marked/Step/SourceLaw.lean#L40) and [the curl covariance split](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/WilsonCoeffUV/Wick/FiniteSplit.lean#L70-L87). Prefer the existing three-dimensional Schur reconstruction whenever it suffices. The [build pins](../BUILD.md#pinned-dependencies) agree with OpenAI’s Lean 4.32. Adapt selected `lgt-ym` arguments to that version and record provenance. Do not mix compiled objects from different toolchains.

### Physical checks

[Coste and Lüscher](https://doi.org/10.1016/0550-3213(89)90127-2) analyze the parity anomaly for three-dimensional lattice QED. Check conventions separately for this SU(2) regulator. [Golterman, Jansen and Kaplan](https://arxiv.org/abs/hep-lat/9209003) relate the induced Wilson current to winding. [Brandt, Das and Frenkel](https://arxiv.org/abs/hep-th/0009236) use axial gauge, analyticity and Ward identities for nonrenormalization beyond one loop. [Del Cima and collaborators](https://arxiv.org/abs/math-ph/9904030) prove perturbative finiteness. None supplies the separated, normalized, interacting inequality above.
