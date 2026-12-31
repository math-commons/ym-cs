# Perturbative matching for the level-one mixed clover pair

**Lean proves perturbative matching of the full Gaussian Wilson term for the mixed clover pair.** At level one the quadratic Wilson phase gives the same scaled response as the centered Chern–Simons model up to a discrepancy tending to zero with the mesh, at each fixed geometry. The Gaussian Wilson response is strictly negative on all sufficiently fine meshes when $g>0$. These are results for the Gaussian comparison.

**The normalized continuum pair has the predicted leading coefficient on small fixed cubes.** The [paper proof](PARITY-PROOF.md) combines [signed matching](FIELD-MATCHING.md), the [Gaussian remainder bound](GAUSSIAN-TAIL.md) and the [centered calculation](ODD-COEFFICIENT.md). The [Lean result](../../Lean/Matching/PhysicalParity.lean) is stated directly for the continuum correlation.

Use the same finite SU(2) regulator and continuum fields as in the [construction](../../REPORT.md). Write $g=g_3^2$, $\beta=4/(ag)$ and $d=na$. The clovers have labels $00$ and $01$ and are separated in direction 2 across the seam of a cube of side $L$. The observable is $d^5$ times the imaginary part of their correlation. The shear has zero mean. The reference subtractions therefore disappear in the [finite moment](../../Lean/Observables/ParityIntegral.lean).

## What cancels in the interacting calculation

At each recorded integration we need to expand the signed weight and the two marked fields using compatible choices of the logarithm. The [common source](../../Lean/FiniteLevel/ParityCommonSource.lean) gives the actual packet and its varying classical prefactor from the same series. The [logarithm identity](../../Lean/FiniteLevel/ParityCommonLog.lean) is local around the unit configuration. The [classical imaginary part](../../Lean/FiniteLevel/ParityPoleReality.lean) vanishes coefficient by coefficient. The [graded identity](../../Lean/FiniteLevel/ParityPhaseGrades.lean) then eliminates the imaginary drift at grade one and the degree-four term at grade two. Higher regular terms can still occur at higher grades.

[Joint ladders](../../Lean/FiniteLevel/ParitySourceScheme.lean) supply such witnesses on the physical histories. [Simultaneous readings](../../Lean/Observables/ParityLagSelection.lean) use these choices on all five edges at each step. This is an existence theorem. It does not require uniqueness of the analytic representations.

* [Grid.initial_match](../../Lean/Observables/ParityFirstMatch.lean) bounds the first interacting increment by a Wilson third cumulant and the existing higher-order error. The conditioned modes in this identity can now be replaced with full Gaussian modes at a quantified cost.
* [Grid.quadratic_history](../../Lean/Observables/ParityMatchBand.lean) approximates the continuum answer to any prescribed accuracy by a nonempty family of finite band sums. Every selected sum contains the quadratic phase contraction and the recent transported field terms. The latter include the response of the real marks and the connected mean. The [latest estimate](FIELD-MATCHING.md) controls these signed terms conditionally.

The order matters. Choose the blocking factor $\ell\ge32$, scheme and rule, then the accuracy, band width $b$, small $L$, large $v$ and controls. For all sufficiently large $u$, fix $d=L/(8v\ell^u)$. Only then take arbitrarily fine meshes $n=2\ell^w$ at this same $d$. Sending $d$ to zero at fixed lattice separation would give a different statement.

## The first interacting step

[Grid.first_schur](../../Lean/Observables/ParityHighStage.lean) compares the direct increment on the signed level-one measure with the first Gaussian increment. The remainder after that step is essential. At fixed positive separation the first increment itself vanishes as the mesh goes to zero. The nonzero Gaussian signal can come from later steps.

Write $n=d/a$, $x=n/\ell$, $z=gd/4$ and $F=\beta/\ell=x/z$. The high displacement uses the selected inverse square root of the Hessian, multiplied by $\epsilon=1/\sqrt F$. The two clovers have the original sites and labels. Each [quadratic probe](../../Lean/Observables/ParityMarkClover.lean) is exactly $\beta n^3$ times the stripped clover $X$ or $Y$ on that displacement. Reference constants cancel. With $H$ the Wilson coefficient defined below, the [weighted direct term](../../Lean/Observables/ParityMarkJoint.lean) is

```math
(\beta n^3)^2\,\kappa_{\mathrm{cut}}(H,X,Y).
```

The [auxiliary tags and clipping operation](../../Lean/FiniteLevel/ParityClipLaw.lean) disappear exactly under the compact law. The law still conditions every triple on the ball of radius $R=\delta/\epsilon$, with $\delta$ the fixed chart width. Removing this restriction requires a quantitative estimate.

* [Product conditioning](../../Lean/FiniteLevel/ParityStandardProduct.lean) identifies the unrestricted law with a standard Gaussian on the Hilbert sum. For $D$ high triples, the probability left out is at most $D C\exp(-R^2/4)$ with [one triple constant](../../Lean/FiniteLevel/ParityStandardTail.lean) $C$.
* Put $e=2\sqrt{D C}\exp(-R^2/8)$. For $e\le1$, [the conditioning estimate](../../Lean/FiniteLevel/ParityEventThird.lean) bounds the change of the third cumulant by $24 e A B C'$ when $A,B,C'$ bound the three root mean squares and their products bound the other four. [Unit box bounds](../../Lean/Observables/ParityHighBudget.lean), homogeneity and [Gaussian moments](../../Lean/FiniteLevel/ParityRadialThird.lean) give these controls for the physical phase and weighted clovers.
* The [cutoff error](../../Lean/Observables/ParityHighDecay.lean) is bounded by a fixed constant times $x^{29}\exp(-\delta^2 x/(8z))$ on sufficiently fine meshes. This deliberately loose estimate uses $D\le 3(8m\ell x)^3$. The original Taylor error decays separately. Both go to zero with $m,\ell,L,g$ and the scheme fixed.

[The unrestricted contribution](../../Lean/Observables/ParityHighSchur.lean) is exactly the Schur increment at zero retained field. [Grid.state_mesh](../../Lean/Observables/ParityStateScale.lean) identifies the complete Gaussian response in the same physical units with $dG_W$. For every continuation of this first Gaussian step, [Grid.remainder_match](../../Lean/Observables/ParityHighRest.lean) reduces the scaled interacting discrepancy, up to a vanishing error, to the difference of the two remaining responses divided by $d$. On the signed side the remainder here is the original expectation minus its direct first increment. No estimate for the remaining transported response is implicit in this subtraction.

## Matching every integration step

The [recorded path](../../Lean/Observables/ParitySchurPath.lean) now retains the microscopic Wilson action. The classical response determines a sequence of Gaussian integrations on exactly its grids. The [ordered decomposition](../../Lean/Observables/ParitySchurList.lean) includes a separate terminal Gaussian integral. The initial state uses the same clover sites and the same value of $\beta$ as the signed observable.

At step $i$ take seven real functions $(H,X,Y,U,V,W,Z)$ of the whitened high modes. In this notation $U,V,W,Z$ are separate entries of the response, with $U$ the connected clover pair and $V,W,Z$ the phase variations of the two marks and the pair. Define

$$
R_\mu=\kappa_\mu(H,X,Y)+
\mathrm{cov}_\mu(H,U)+\mathrm{cov}_\mu(X,W)+
\mathrm{cov}_\mu(Y,V)+\mathbb E_\mu Z .
$$

* On the signed side the [entries](../../Lean/Observables/ParityJointResponse.lean) use the effective quadratic phase, the real reference marks and inherited pair, and the imaginary second differences of the transported remainders. The common-source cancellation identifies the sum of all five signed correction terms with $R_{\mathrm{cut}}$. This identity is independent of the choice of compatible readings.
* On the Gaussian side the [entries](../../Lean/FiniteLevel/ParityGaussianCarry.lean) come from conditional means, covariances and third cumulants. The [step identities](../../Lean/Observables/ParityJointSteps.lean) put both sets of entries on the same high coordinates. The Gaussian uses the full standard law. The two sets of entries may differ.

Write $D_i=R_{{\mathrm{cut}},i}/d-(\beta n^3)^2 R_{{\mathrm{full}},i}/d$ with $\beta$ the microscopic coupling. Let $T$ be the terminal Gaussian response scaled by $(\beta n^3)^2/d$. For the scaled interacting observable $S$ and full Gaussian Wilson prediction $G_W$, [the complete bound](../../Lean/Observables/ParityJointSum.lean) is

$$
\left|S-G_W-\left(\sum_iD_i-T\right)\right|
\le C_r(g/4)^2d+C_P(g/4)^3d^2 .
$$

The constants on the right are fixed before the mesh is refined. This bound measures the price of replacing the signed integral with its local responses. It gives **no smallness bound yet on the sum inside the parentheses**.

[The band version](../../Lean/Observables/ParityJointBand.lean) sums $D_i$ over $w-b\le i<w+b$. It subtracts the Gaussian complement together with $T$ and adds the known signed tail price to the right side. This leaves a finite number of local comparisons even when $w$ is arbitrarily large. Each entry can still depend on the preceding history.

## The five differences on the common Gaussian law

One can [remove the high-mode cutoffs](../../Lean/Observables/ParityReleaseGrid.lean) from all the signed **response integrals**. The nonlinear integration defining each transported field still uses its original cutoff. In particular the argument does not replace the interacting measure by a Gaussian.

For $z=gd/4\le1$, a sufficiently large terminal coupling and the common readings, the [per-step error](../../Lean/Observables/ParityReleaseBound.lean) before division by $d$ is at most

$$
C z^3 \beta_i^{27}\exp\!\left(-\frac{\delta^2}{8\ell}\beta_i\right).
$$

The estimate uses [quadratic homogeneity in all high directions](../../Lean/Observables/ParityResponseRay.lean), [a count of at most $3(Lg/4)^3\beta_i^3$ high triples](../../Lean/Observables/ParityReleaseVolume.lean) and a Gaussian tail bound on the entire response. The [sum over scales](../../Lean/Observables/ParityReleaseSum.lean) after division by $d$ is bounded by $C'(g/4)^3d^2$ uniformly in the number of fine steps. The constants can depend on the scheme and $Lg/4$. The required lower bound on the terminal coupling holds for sufficiently large $v$ in the prescribed order of choices.

Now take both responses with respect to the same full standard Gaussian $\mu_i$. Put $\alpha=\beta n^3$. On the Gaussian side multiply $X,Y,V,W$ by $\alpha$ and $U,Z$ by $\alpha^2$, subtracting the values at the origin in the mark and phase fields. The connected pair and triple already vanish there. This [normalization](../../Lean/Observables/ParityReferenceScale.lean) and [centering](../../Lean/Observables/ParityReentryCenter.lean) multiply the response by exactly $\alpha^2$. At **every** step [the two real reference fields](../../Lean/Observables/ParityReferenceGrid.lean) are then pointwise equal to $X,Y$ on the signed side. This statement concerns the quadratic coefficients of the reference clovers. It does not identify the full nonlinear marks with polynomials.

Use $s$ for signed, $G$ for the normalized Gaussian fields, $\Delta f=f_s-f_G$ and $\widetilde f=f-\mathbb E_{\mu_i}f$. The [exact integrable difference](../../Lean/Observables/ParityReentryDifference.lean) at step $i$ is $d^{-1}\int \mathcal D_i\,d\mu_i$, with

$$
\mathcal D_i =
 \Delta\widetilde H\,(\widetilde X\widetilde Y + U_s)
 +\widetilde H_G\,\Delta U
 +\widetilde X\,\Delta W+\widetilde Y\,\Delta V+\Delta Z .
$$

[At the microscopic step](../../Lean/Observables/ParityInitialIdentity.lean) the unrestricted discrepancy vanishes exactly. The [full comparison](../../Lean/Observables/ParityReleaseHistory.lean) approximates the scaled continuum imaginary part minus the centered model by

$$
\frac1d\sum_i\mathbb E_{\mu_i}\mathcal D_i - T .
$$

The band version retains the same integrals for $w-b\le i<w+b$ and subtracts the Gaussian contribution outside the band as well as $T$. Both approximations attain any prescribed positive tolerance by choosing the blocking scheme, taking $b$ large, $L$ small, $v$ large, fixing the controls, then taking $u$ large and finally $w$ large. The approximation is uniform over the admitted histories at these parameters. Smallness of the displayed expression itself is open.

## The first possible difference

At step one, write $A$ for the new high field expressed on the retained grid of step zero. On the [interacting side](../../Lean/Observables/ParityReentrySecond.lean) evaluate four signed integrals from the first cut along $\exp(tA)$. Denote the unmarked integral by $D$ and the marked ones by $D_X,D_Y,D_{XY}$. They use the actual nonlinear action and marks. The denominator is nonzero near zero. Read off symmetric second-order coefficients as follows.

* $H_s$ comes from the phase of $D$ relative to the identity, using the [local half-argument of the ratio of turns](../../Lean/Observables/ParityReentryPhase.lean).
* $V_s,W_s$ come from the imaginary parts of $D_X/D,D_Y/D$.
* $U_s+iZ_s$ comes from $D_{XY}/D-(D_X/D)(D_Y/D)$. Identifying both components here uses [a first-step identity for the real pair](../../Lean/Observables/ParityReentryReal.lean).

On the [Gaussian side](../../Lean/Observables/ParityReentryFree.lean) the same $A$ enters the conditional Schur law. Take the difference between the conditional value at $A$ and its value at zero. Before mark scaling, the five quantities are the mean of the Wilson quadratic phase, the covariance of the two clovers, the two phase–clover covariances and the connected third cumulant.

More explicitly, let $a$ be the linear lift of $A$ and $\eta$ the independent high field. Define $B_f=f(a+\eta)-f(a)-f(\eta)+f(0)$. For quadratic $f,g,h$ with possible constant parts, [the covariance difference](../../Lean/Observables/ParityPolarPair.lean) is $\mathbb E[B_f B_g]$. The [third cumulant difference](../../Lean/Observables/ParityPolarTriple.lean) is

$$
\mathrm{cov}(h(\eta),B_fB_g)
+\mathrm{cov}(f(\eta),B_hB_g)
+\mathrm{cov}(g(\eta),B_hB_f).
$$

These identities apply again at every later Gaussian step because [all seven entries remain quadratic up to constants](../../Lean/Observables/ParityPolarHistory.lean). The next sections estimate the signed derivatives against these formulas and retain the terminal contribution.

## The real connected pair has a vanishing contribution in the band

Write $z=gd/4$, $F_i=\beta_i/\ell$ for the coupling at the exit of cut $i$ and $x_i=zF_i$. Near the separation scale, $x_i$ stays in a compact subinterval of $(0,\infty)$ for fixed band width. We can replace the first two terms of $\mathcal D_i$ by

$$
\Delta\widetilde H\,(\widetilde X\widetilde Y+U_G)
+\widetilde H_s\,\Delta U .
$$

This exact rearrangement puts the **signed** phase on the pair error. We have a row estimate for this phase. The second term then costs $O_b(z^2)$ in expectation per cut before division by $d$. Here is how the estimate is obtained.

1. **Compare one cut.** The quadratic coefficient of the signed real covariance contains an explicit [clipped Gaussian contraction](../../Lean/Observables/ParityCrossActual.lean). It is the unrestricted covariance difference times one scalar variance factor $f_i$ of a truncated three-dimensional Gaussian. The same factor works for [arbitrary linear probes](../../Lean/FiniteLevel/ParityCrossSlots.lean) and any number of modes. The [remaining quadratic series](../../Lean/Observables/ParityPairExpansion.lean) has an absolute spatial cost bound. Gauge invariance removes the [linear term](../../Lean/Observables/ParityGaugeFirst.lean), so only the linear lift of the field enters the inherited quadratic coefficient.
2. **Keep the scale factors.** In the [real pair recursion](../../Lean/Observables/ParityBondRule.lean) the old error is evaluated at the Schur lift. The new real covariance coefficient costs at most a constant times $F_i x_i^6 e^{-c x_i}$ on unit angular fields. The series remainder costs $C x_i^6 e^{-c x_i}$. Since $|1-f_i|\le C'/F_i$ and $f_i\ge 1/2$ once the terminal coupling is large enough, [solving for the error](../../Lean/Observables/ParityBondBound.lean) removes the entire factor $F_i$.
3. **Sum the inherited error.** The [axial tree](../../Lean/FiniteLevel/ParityLiftTree.lean) and [kernel estimates](../../Lean/FiniteLevel/ParityLiftPhysical.lean) give a uniform norm bound $K$ for the unrotated lift. Choose an integer $p$ with $2K^2\le 2^p$. Since $x_i\ge 2x_{i+1}$, the power $x_i^p$ absorbs the lift in the [induction](../../Lean/Observables/ParityLiftBound.lean). The [high field](../../Lean/Observables/ParityLiftHigh.lean) brings in $F_i^{-1/2}$ in each argument. Thus for every noise input $Y$,
   $$x_i^{p+1}|\Delta U_i(Y)|\le C z\|Y\|_\infty^2.$$
   The [constant](../../Lean/Observables/ParityLiftNoise.lean) is independent of mesh depth. The norm is the maximum Euclidean length of the color triples.
4. **Contract with the phase.** For a quadratic polynomial $f$ satisfying $|f(Y)|\le B\|Y\|_\infty^2$ and a color-diagonal matrix with absolute row sums at most $R$, the [Gaussian covariance](../../Lean/FiniteLevel/ParitySignBound.lean) of its quadratic form with $f$ is bounded by $12BR$ in absolute value. [Finite sign averaging](../../Lean/FiniteLevel/ParitySignSum.lean) decomposes the matrix into products of bounded linear probes. [Gaussian differentiation](../../Lean/FiniteLevel/ParitySignPair.lean) gives the polarized quadratic coefficient for each product. No factor counting the modes appears. The [actual phase](../../Lean/Observables/ParitySignGrid.lean) has $R\le C/F_i$, giving the [uniform estimate](../../Lean/Observables/ParitySignCost.lean)
   $$x_i^{p+2}|\mathrm{cov}_{\mu_i}(H_s,\Delta U_i)|\le C' z^2.$$

After division by $d$ and summation over $2b$ cuts, the [error](../../Lean/Observables/ParitySignBand.lean) is bounded by $C_b(g/4)^2d$. The constant may grow with $b$. The [ordered limit](../../Lean/Observables/ParitySignHistory.lean) chooses $b$ before taking $d$ small. The four [remaining terms](../../Lean/Observables/ParitySignReduced.lean) in each integral are

$$
\Delta\widetilde H\,(\widetilde X\widetilde Y + U_G)
+\widetilde X\,\Delta W+\widetilde Y\,\Delta V+\Delta Z .
$$

From the sum of their expectations divided by $d$, subtract the Gaussian coefficients outside the band and the terminal coefficient. This approximates the continuum discrepancy to arbitrary accuracy in the stated order of choices. A bound on the resulting quantity is still required.

## The phase discrepancy also vanishes in the band

At every cut the uncentered high-mode difference $\Delta H_i$ is [exactly a sum of site contributions](../../Lean/Observables/ParityPhaseHigh.lean). Each is the imaginary part of a quadratic Taylor coefficient. No branch of the logarithm of the partition function is chosen. The starting phase is that of the actual Wilson determinant.

* For the restricted density $J$ use $\theta(J)=J/\bar J$. One step of the [signed integral](../../Lean/Observables/ParityPhaseFactor.lean) gives $\theta(J_{\mathrm{out}}(U))=\theta(J_{\mathrm{in}}(E(U)))\,\theta(\exp(\sum_y R_y(U)))$ on the real low chart. The stationary center is $E(U)$. The real Jacobian cancels. The logarithm of the relative high integral has [gauge-invariant rows](../../Lean/Observables/ParityPhaseOrbit.lean) with [spatial series cost](../../Lean/Observables/ParityPhaseRows.lean) at most $C/F_i$ per site.
* A term transported through $j$ classical lifts costs at most $B\ell^{-4j}$ times its original cost. At most $\ell^3$ sites enter each parent. The [grouping estimate](../../Lean/Observables/ParityPhasePush.lean) and [induction](../../Lean/Observables/ParityPhaseBudget.lean) therefore keep the **accumulated** cost below $C'/\beta_i$ per site at the input of cut $i$. Removing these terms leaves exactly [the Gaussian phase coefficient](../../Lean/Observables/ParityPhaseHistory.lean) along analytic paths through the identity. Stationarity makes that coefficient independent of path acceleration.
* The high displacement supplies another $1/F_i$ in a quadratic expression. To sum over sites, test the mixed derivative against a bounded noise configuration and a unit perturbation on one link. [Decay of the high lift](../../Lean/Observables/ParityRootDecay.lean) and the [spatial weight](../../Lean/FiniteLevel/ParityRootMixed.lean) propagate the localization from the perturbed link to the origin of the series. Summing gives a [bound independent of volume](../../Lean/Observables/ParityRootTouch.lean) of $C''/F_i^2$ on this mixed derivative.
* For a quadratic $H$ vanishing at zero, let $R$ bound these derivative tests. Suppose $|f(Y)|,|g(Y)|\le B\|Y\|_\infty^2$. A [finite sign expansion](../../Lean/FiniteLevel/ParityMatrixTest.lean) allows arbitrary color mixing. Gaussian integration by parts gives $|\mathrm{cov}(H,f)|\le6BR$ and $|\kappa_3(H,f,g)|\le48B^2R$ on the [product law](../../Lean/FiniteLevel/ParityMatrixProduct.lean). [Both real clovers and the Gaussian pair](../../Lean/Observables/ParityRootTests.lean) satisfy the required tests with constants bounded for fixed $b$.

Consequently $|\kappa_3(\Delta H,X,Y)+\mathrm{cov}(\Delta H,U_G)|\le C_b z^2$ before division by $d$. The [band sum](../../Lean/Observables/ParityRootBand.lean) after division costs at most $C_b'(g/4)^2d$, uniformly in refinement. No uniformity as $b\to\infty$ is asserted.

## Reduction to three mixed terms

The [phase reduction](../../Lean/Observables/ParityRootHistory.lean) approximates the scaled interacting continuum response minus the centered model, to any prescribed tolerance in the same order of choices, by

$$
\frac{1}{d}\sum_{w-b\le i<w+b}
\mathbb E_{\mu_i}\!\left[\widetilde X_i\Delta W_i+\widetilde Y_i\Delta V_i+\Delta Z_i\right]
-\left(\sum_{i\ \mathrm{outside\ the\ band}} G_i+T\right).
$$

Here $G_i$ and $T$ are the physically scaled Gaussian increments and terminal response. The two mixed phase–clover errors and the connected phase–pair error contain effects of all earlier cuts. Smallness of the phase discrepancy by itself gives no estimate on those terms. The Gaussian contribution in parentheses must also be controlled, either separately or together with the sum.

## The signed phase–clover terms can be removed

Write $V=HX$ and $W=HY$ for the mixed **entries** of the response state. They record conditional covariances on the Gaussian side. Fix a lag $p$ in blocking steps, distinct from the number $n=d/a$ of lattice spacings. Define $V^{[p]}_{G,j},W^{[p]}_{G,j}$ by taking the normalized Gaussian mixed entries at the input to cut $j-p$, subtracting their values at zero and evaluating them on the high field of cut $j$ lifted back to that input. There are no covariance updates during this last transport. The [linear maps](../../Lean/Observables/ParityEarlyLift.lean) use the actual Schur history. We take $w\ge b+p$ so the old cut exists throughout the band.

For either mixed entry $M$, the new bound has two parts.

1. **Recent steps.** Let $L_i$ denote the low lift at cut $i$, and $Q_i$ the difference between the signed and normalized Gaussian quadratic entries on retained fields. The [exact recursion](../../Lean/Observables/ParityMixedUpdate.lean) is $Q_{i+1}(A)=Q_i(L_i A)+e_i(A)$. For $x_i=zF_i$, $F_i=\beta_i/\ell$, $z=gd/4$, the [one-step theorem](../../Lean/Observables/ParityDriftSingle.lean) gives
   $$
   |e_i(A)|\le C\frac{x_i^3}{F_i}\|\mathrm{direction}(A)\|_\infty^2.
   $$
   The directions are in chart units. For any fixed $p$, [iteration](../../Lean/Observables/ParityEarlyBound.lean) and [evaluation on high noise](../../Lean/Observables/ParityEarlyTest.lean) bound the last $p$ errors by $C_p x_j z^2\|Y\|_\infty^2$. The constants can grow with $p$.
2. **Older signed part.** The odd mark at cut $j-p$ has a third-power size bound in the scale. The [classical lift](../../Lean/Observables/ParityEarlyAdvance.lean) saves four powers at each step. This leaves [one inverse power of $\ell$ per step](../../Lean/Observables/ParityEarlyTransport.lean). The old signed term on high noise costs at most [a constant times $x_j^2 z\ell^{-p}\|Y\|_\infty^2$](../../Lean/Observables/ParityEarlyNoise.lean). The old Gaussian term remains with a minus sign.

The sup norm in these bounds is on the input to a quadratic form. Estimating the expectation of that norm could lose uniformity in volume. Instead the [quadratic covariance inequality](../../Lean/Observables/ParityEarlyCov.lean) bounds the covariance of two such tests with constants $B,C$ by $24BC$, independent of the number of sites.

### Why the one-step comparison gains an inverse coupling

* The [common representation](../../Lean/FiniteLevel/ParityCommonSource.lean) keeps the phase fixed under variation of the classical parameter at **moving** low and high fields. [Analytic continuation](../../Lean/Observables/ParityPoleContinuation.lean) extends the identity of doubled phases. [Separate scaling of the two variables](../../Lean/Observables/ParityDriftDifference.lean) isolates the mixed low–high derivative. [Phase identification](../../Lean/Observables/ParityDriftCross.lean) expresses it as the polarization of the Gaussian phase plus the accumulated site terms.
* Expand the conditional mean about its value at the stationary center. For the real mark the first imaginary term is the product of the linear high variation of the real mark and the linear high variation of the phase. The [integrated coefficient](../../Lean/Observables/ParityDriftFactor.lean) follows by dominated convergence. [The expansion on every retained field](../../Lean/Observables/ParityDriftGlobal.lean) has a Gaussian covariance difference multiplied by the scalar cutoff factor, plus two angular errors. Their [combined price](../../Lean/Observables/ParityDriftCost.lean) is $O(x_i^3/F_i)$. The [size of the generated coefficient](../../Lean/Observables/ParityDriftFee.lean) and the cutoff loss suffice to [remove that factor](../../Lean/Observables/ParityDriftBound.lean) for $F_i$ above a fixed threshold.
* The covariance still involves the accumulated phase error. [Gaussian integration by parts](../../Lean/Observables/ParityDriftVector.lean) turns it into one mixed derivative of the reference clover. Its second argument is the high covariance applied to the derivative of the phase error. A [localized column test](../../Lean/Observables/ParityDriftColumn.lean) and the Riesz representation bound this displacement by [$C/F_i^2$ times the input norm](../../Lean/Observables/ParityDriftProject.lean). The reference clover costs $O(F_i x_i^3)$. [Polarization](../../Lean/Observables/ParityDriftResponse.lean) gives the same $O(x_i^3/F_i)$ suppression.

## The last signed field in the matching estimate

[Grid.residual_history](../../Lean/Observables/ParityEarlyHistory.lean) reduces the scaled interacting continuum response minus the centered model to

$$
R_{b,p}=
\frac1d\sum_{w-b\le j<w+b}\mathbb E_{\mu_j}
\left[ Z_{s,j}-Z_{G,j}
-\widetilde X_j W^{[p]}_{G,j}
-\widetilde Y_j V^{[p]}_{G,j}\right]
-\left(\sum_{j\ \mathrm{outside\ the\ band}}G_j+T\right).
$$

The only signed field still evaluated here is $Z_s$, the connected phase–pair entry. The two real marks agree exactly. For a fixed history the [window error](../../Lean/Observables/ParityEarlyWindow.lean) relative to the preceding three-term formula is bounded by
$$
 C_{b,p}\,d+C_b\,\ell^{-p}.
$$
For every tolerance choose a sufficiently large band width $b$, small $L$, large $v$, the supplied controls and then sufficiently large lag $p$. With these fixed, take $u$ large and then $w$ large. The histories exist and the approximation holds for every admitted set of shared readings. No estimate uniform in $p$ is required for the first term.

The next reduction separates the displayed residual into local and Gaussian terms. The identity [for the mixed history](../../Lean/Observables/ParityMixedHistory.lean) writes $Z_s-Z_G$ as a sum of earlier discrepancies for the connected pair. Its one-step comparison must account for both the generated mean of the old bond and the newly generated conditional covariance. The [one-sided criterion](../../Lean/Observables/ParityEarlyHistory.lean) only needs an upper bound by the sign reserve for arbitrarily large $u$ and, for each such $u$, arbitrarily large $w$. A vanishing two-sided estimate would give leading-order interacting matching in the stated limiting regime.

## The two estimates needed for interacting matching

This is an intermediate criterion. The [comparison using a second length](FIELD-MATCHING.md) replaces its local test and modifies the remainder.

[Grid.trace_history](../../Lean/Observables/ParityTraceHistory.lean) expresses the discrepancy of the interacting continuum observable from the centered model, up to any prescribed absolute error, as

$$
D_{b,p}-R^G_{b,p}.
$$

The representation holds on a nonempty family of histories with shared readings. It uses the same band $I_b=[w-b,w+b)$ and the same lag $p$ for all its terms. For a quadratic entry write $Q^{[p]}_j$ for the value at $j-p$, centered by subtraction at zero and transported to $j$ without any new contributions. Use the physical factors for both marks. Write $\Delta Z=Z_s-Z_G$. Then

$$
\begin{aligned}
D_{b,p}&=\frac1d\sum_{j\in I_b}
  \mathbb E_{\mu_j}[\Delta Z_j-(\Delta Z)^{[p]}_j],\\
R^G_{b,p}&=\frac1d\sum_{j\in I_b}\mathbb E_{\mu_j}
  [Z^{[p]}_{G,j}+\widetilde X_j W^{[p]}_{G,j}
                  +\widetilde Y_j V^{[p]}_{G,j}]
  +\sum_{j\notin I_b}G_j+T.
\end{aligned}
$$

Here $\mu_j$ is the unrestricted high Gaussian law. The first line uses just the last $p$ increments of the connected discrepancy. Incoming data at those increments can still depend on the entire history. The second line is purely Gaussian once the path is given. Its sign in the comparison comes from subtracting the Gaussian prediction.

The [old signed term](../../Lean/Observables/ParityTraceEntry.lean) obeys the same four-power estimate under classical transport as the two odd single marks. If a quadratic function $Q$ satisfies $|Q(Y)|\le B\|Y\|_\infty^2$, then [the trace bound](../../Lean/Observables/ParityTraceMean.lean) gives $|\mathbb E Q|\le 6B$. This uses the identity $2\mathbb E Q=\mathrm{cov}(\|Y\|_2^2,Q)$ and a finite expansion in signs. The [price for dropping that term](../../Lean/Observables/ParityTraceBand.lean) is at most $C_b\ell^{-p}$ after division by $d$ and summation.

### The local comparison

For a retained angular direction $u_0$ of norm at most one, let $A$ denote the corresponding tangent and use the symmetric coefficient
$$
 [t^2]F=\lim_{t\to0}\frac{F(t)+F(-t)-2F(0)}{2t^2}.
$$
Vary the background along $t u_0$ in the integration chart. The exact signed update is the change of the inherited bond mean plus the new conditional covariance. Keep high orders below four for the mean and below six for the covariance. Call the resulting function $P(t)$. [The limit exists](../../Lean/Observables/ParityTraceOrders.lean) and replacing the exact coefficient by $[t^2]P$ costs at most
$$
 z(C_1 x_i^2+C_2 x_i^5)e^{-c x_i}\le C_0 z .
$$

For the **unscaled** Gaussian state just before this step, let $K$ be the conditional Gaussian law at retained field $A$. Form
$$
 J(A)=\kappa_K(H,X,Y)+\mathrm{cov}_K(H,U)
       +\mathrm{cov}_K(X,W)+\mathrm{cov}_K(Y,V).
$$
The conditional mean of the old $Z$ contributes only its transported quadratic part after subtracting at zero, by [the Gaussian identity](../../Lean/FiniteLevel/ParityMixedGaussian.lean). Put $\alpha=\beta n^3$ using the microscopic coupling and $n=d/a$. The [local test](../../Lean/Observables/ParityTraceMatch.lean) is

$$
 \left|\mathrm{Im}[t^2]P-\alpha^2(J(A)-J(0))\right|\le\delta
 \qquad(\|u_0\|_\infty\le1).
$$

For each $j\in I_b$, impose this test at each step $j-p\le i<j$. There may be different admissible series representations for the different steps. [Propagation of this bound](../../Lean/Observables/ParityTraceCriterion.lean) gives
$$
 |D_{b,p}|\le C_{b,p}(C_0 z+\delta).
$$
The proof uses [quadratic homogeneity](../../Lean/Observables/ParityTraceMatch.lean), the norm bound $K_0$ for one linear lift, and the recurrence $A_0=0$, $A_{r+1}=K_0^2 A_r+1$. The high displacement contributes $1/F_j=z/x_j$ before division by $d$. No factor proportional to the number of high modes enters.

### What the conditional conclusion says

[Grid.order_estimate](../../Lean/Observables/ParityOrderWilson.lean) chooses the odd blocking factor, scheme and rule. Given any $\epsilon>0$, choose $b$ sufficiently large, $L$ sufficiently small, $v$ sufficiently large, the supplied controls, then $p$ sufficiently large. There is a $\delta>0$ fixed **before** $u$ and $w$. For all sufficiently large $u$ and, at each such $u$, all sufficiently large $w$, the histories exist. On every shared history satisfying the local test the two estimates are

$$
 |S-G_W+R^G_{b,p}|<\epsilon,\qquad
 |d^5P_1(d)-G_W+R^G_{b,p}|<\epsilon .
$$

The first observable is on the finite mesh. The second is the continuum observable at the same separation. **The theorem does not prove that a history passes the local test.** Nor does it bound $R^G_{b,p}$. The [subsequent calculation](FIELD-MATCHING.md) avoids this local test by keeping an additional Gaussian contribution. For the [strict sign criterion](../../Lean/Observables/ParityTraceTests.lean), it suffices to pass the local tests with arbitrarily small tolerance and have $R^G_{b,p}\ge-\mathrm{reserve}(g)/2$ on the same histories, at arbitrarily large $u$ and then arbitrarily large $w$. The corresponding two-sided criterion with $|R^G_{b,p}|\le\epsilon/3$ gives comparison on arbitrarily fine meshes. These existence criteria alone would not give a bound on every refinement sequence.

### Explicit finite expansion for the local test

The [polynomial form](../../Lean/Observables/ParityFourthReading.lean) uses the conditioned Gaussian on the clipped chart, with its auxiliary tags. Work at the moving background. Write $L_r$ for the high order $r$ in the logarithm of the relative weight, $T_2=L_2+L_1^2/2$, and $X_r,Y_r,B_r$ for the two mark and inherited bond variations with their outer weights stripped. For a field $F$ let $M_F=\mathbb E[F_2+L_1 F_1]$. Using the weights of the corresponding analytic chart, the [exact retained expression](../../Lean/FiniteLevel/ParityFourthChart.lean) is
$$
\begin{aligned}
P(t)&=w_B M_B+w_Xw_Y\left(\mathbb E[X_1Y_1]+C_4\right),\\
C_4&=\mathbb E[X_1Y_3+X_2Y_2+X_3Y_1
             +L_1(X_1Y_2+X_2Y_1)+T_2X_1Y_1]\\
   &\quad-\mathbb E[T_2]\mathbb E[X_1Y_1]-M_XM_Y .
\end{aligned}
$$

Both subtractions are required. The first comes from division by the fluctuating integral and the second from the product of the two normalized means. [Normalization in Lean](../../Lean/FiniteLevel/ParityFourthNormalize.lean) uses the exact product identity in the absolutely summable series algebra. The formula concerns finite **high orders**. The [signed moment formula](../../Lean/Observables/ParityMomentFormula.lean) now extracts the background coefficient as well.

## The corrected Gaussian comparison

[Grid.priced_estimate](../../Lean/Observables/ParityFieldWilson.lean) retains an older Gaussian phase–clover covariance inside each recent step. The [derivation](FIELD-MATCHING.md) explains the resulting sign, the scalar inequalities and the remaining [Gaussian estimate](GAUSSIAN-TAIL.md).

## The full quadratic phase

For a real three-color link field $A$, let $D$ be the Wilson matrix with the prescribed seam signs. Around the trivial field put

```math
H(A)=\tfrac12\,\partial_t^2\big|_0\,
\mathrm{Im}\log\frac{\det D(\exp(tA))}{\det D(1)}.
```

The [normalized determinant has zero derivative](../../Lean/FiniteLevel/ParityWilsonWard.lean). Its imaginary part and its [logarithmic phase](../../Lean/FiniteLevel/ParityWilsonPhase.lean) have the same Hessian. Its pairing with a periodic gradient vanishes by the Ward identity. Constant fields on the torus require an extra argument. [Translations and inversion](../../Lean/FiniteLevel/ParityWilsonHarmonic.lean) kill every pairing with a constant direction. Removing the mean from a flat field then gives a periodic gradient. Thus $H$ [depends only on plaquette curls](../../Lean/FiniteLevel/ParityWilsonCurl.lean). All of this concerns the Hessian at the trivial field. It does not eliminate nonlinear dependence on torus holonomies.

The [measured high-mode kernel](../../Lean/Observables/ParityKernelMatch.lean) equals $H$ on the exact whitened high displacement in every direction. The source formula agrees with it on the permitted box. The cutoff in the average still matters.

## The Gaussian history

[Total cumulance](../../Lean/FiniteLevel/ParityThirdTower.lean) splits a third cumulant into the conditional third cumulant, the third cumulant of conditional means and three covariances of a conditional mean with a conditional covariance. [Polynomial integrability](../../Lean/FiniteLevel/ParityGaussianPolynomial.lean) and the [actual Schur split](../../Lean/FiniteLevel/ParityRouteCondition.lean) justify these identities as Gaussian integrals.

The [response state](../../Lean/FiniteLevel/ParityGaussianCarry.lean) records the three single marks, their three pair terms and the connected triple. Subtracting values at the identity moves a constant into the scalar increment exactly once. The [two-step equality and arbitrary-depth sum](../../Lean/FiniteLevel/ParityRouteTelescope.lean) retain the final coarse response. The [Maxwell comparison](../../Lean/FiniteLevel/ParityWilsonMaxwell.lean) identifies this sum with the third cumulant on the real Maxwell curl law for any two polynomial curl observables. The complex interacting density requires a separate estimate.

See the [original research plan](PARITY-MASTER-PLAN.md) for the limit order, error budget and stronger coefficient target.

## The finite-lattice coefficient

Write $G=D(1)^{-1}$, $V(u)=D'(1)[u]$ with link tangent $u$, and $B(u,v)$ for the Hessian of the imaginary phase. Then

```math
B(u,v)=-\mathrm{Im}\mathrm{tr}(G V(u) G V(v)),\qquad H(u)=B(u,u)/2.
```

The [determinant calculation](../../Lean/FiniteLevel/ParityDiracTrace.lean) also produces a term with one propagator. Translation averaging, with the seam twists, gives [conjugation under inversion of each link](../../Lean/FiniteLevel/ParitySingleTrace.lean) for the single trace. Its imaginary part is odd in the chart and [its entire Hessian is zero](../../Lean/FiniteLevel/ParityWilsonBubble.lean). The [vertex formula](../../Lean/FiniteLevel/ParityDiracVertex.lean) specifies both projected hops with the seam signs.

For the normalized links $\exp(tA)$ at $\beta=t^{-2}$, the [bare numerator](../../Lean/FiniteLevel/ParityBareNumerator.lean) divided by $t^2$ converges pointwise to the Maxwell weight times $HXY$. Here $X$ and $Y$ are the leading [diagonal and shear clovers](../../Lean/FiniteLevel/ParityCloverQuadratic.lean), built from the four oriented curls at each site. The [exact normalization](../../Lean/Observables/ParityBareNormalization.lean) keeps the relative partition function. Passing the pointwise limit through the changing, growing-dimensional integral remains unjustified.

For the Gaussian calculation let $p_X,p_Y$ be the covariance profiles on links of the two linear curl probes, both in color zero, with the diagonal site at $n e_2$ and the shear site at zero. Write $E$ for the scaled diagonal Maxwell covariance. At each finite grid the comparison is

```math
G_W=\frac{g n^5}{4}\,\kappa_3(H,X,Y)=6E B_W,
\qquad B_W=\frac g4 n^2 B(p_X,p_Y).
```

[Gaussian integration by parts](../../Lean/FiniteLevel/ParityGaussianStein.lean) gives the [connected Wick trace](../../Lean/FiniteLevel/ParityWickTrace.lean). Axial orthogonality and [color symmetry](../../Lean/Observables/ParityWilsonSingle.lean) leave two pairings in each of the three colors. The [seam calculation](../../Lean/Observables/ParityWilsonSeam.lean) fixes the order of the probes and the positive separation. The [mixed Gaussian pair without the phase](../../Lean/Observables/ParityWilsonTest.lean) is zero.

## What would suffice

The [exact error split](../../Lean/Observables/ParityCubeComparison.lean) compares the scaled interacting moment $S$ first with $G_W$, then with the centered prediction $6 E B_{\mathrm{model}}$. The second error tends to zero. For the sign alone, [Grid.interacting_signal](../../Lean/Observables/ParityRegulatorMatch.lean) requires $S-G_W\le\mathrm{reserve}(g)$ on arbitrarily fine grids at one fixed separation. The [paper argument](PARITY-PROOF.md) works directly with the continuum comparison, which already includes the nonlinear contribution and the signed partition function. The finite-lattice version follows by the [paired lattice and continuum estimate](FIELD-MATCHING.md#scales-and-quantifiers) with the same Gaussian remainder. The [path estimates](../../Lean/Matching/WilsonSpatial.lean) follow from [Wilson regularity](../../Lean/Matching/WilsonRegularity.lean).

The [coefficient calculation](ODD-COEFFICIENT.md) gives $s=1/\pi$, $E\to-1/(4\pi)$ and $B_W\to gs/(16\pi)$ on paper. Thus the predicted scaled response is $-3g/(32\pi^3)$. The [new criterion](../../Lean/Observables/ParityScalarCriterion.lean) shows that matching the leading Gaussian term is equivalent to smallness of one explicit Gaussian remainder in the specified order of limits.

## The common Fourier line

The finite calculation now reaches the full momentum sum. With $N$ sites per side let $p$ range over antiperiodic fermion momenta and $k$ over periodic transfers. Write $r=p+k$ modulo $2\pi$. The [basis change](../../Lean/FiniteLevel/ParityBlochFrame.lean) keeps spin and color indices. The [free propagator](../../Lean/FiniteLevel/ParityBlochInverse.lean) is the one used in the slope calculation. The [vertex](../../Lean/FiniteLevel/ParityBlochSpin.lean) for direction $i$ uses the symbol derivative at $(p+r)/2$ and the factor $\exp(i(r_i-p_i)/2)$. The reverse hop uses the same seam. The [two-color trace](../../Lean/FiniteLevel/ParityBlochResponse.lean) includes both charges. For a transfer in direction 2 the [transverse entry](../../Lean/FiniteLevel/ParityBlochMultiplier.lean) agrees with the integrand used for the slope.

The following formulas give the [exact reduction](../../Lean/Observables/ParityBlochReduction.lean). Put $a(p)=2-\sum_i\cos p_i$, $b_i(p)=\sin p_i$, $c_i(p)=\cos p_i$, $M(p)=a(p)^2+|b(p)|^2$. Use bars for arithmetic means at $p,r$. Define

```math
W(p,r)=-4\frac{a(p)\bar c_0\bar c_1\bar c_2-
 \sum_i b_i(p)\bar b_i\prod_{j\ne i}\bar c_j}{M(p)M(r)},
\qquad A_N(k)=\frac{1}{N^3}\sum_p W(p,p+k).
```

[Exchanging the two momenta](../../Lean/Observables/ParityBlochExchange.lean) cancels one inverse Laplacian. The [scalar](../../Lean/Observables/ParityBlochWeight.lean) satisfies $W(p,r)=W(r,p)$ and $W(p,p)=-4\,\mathrm{radial}(p)$. The slope $s$ is the integral average of this diagonal. Write $\lambda(k)=\sum_i(2-2\cos k_i)$ and $F(k)=\prod_i \frac{1+\cos k_i}{2}$. Then

```math
\begin{aligned}
T_N[f]\,(n)&=\mathrm{Re}\frac1{N^3}\sum_{k\ne0} e^{ink_2}\frac{-i\sin k_2}{\lambda(k)}f(k),\\
B_W&=\frac g4 n^2 T_N[A_N]\,(n),\qquad
B_{\mathrm{model}}=\frac g4 n^2 T_N[sF]\,(n).
\end{aligned}
```

The zero mode contributes zero. These identities keep the full Brillouin zone.

## Mesh-limit proof

Let $s_N=N^{-3}\sum_p W(p,p)$, with $p$ on the antiperiodic grid. For every fixed positive integer $m$ and $N=8mn$, Lean proves

```math
|T_N[A_N-s_N F]\,(n)|\le C_m N^{-3},\qquad
|T_N[F]\,(n)|\le D_m N^{-2},\qquad s_N\to s.
```

1. The [scaled differences](../../Lean/FiniteLevel/ParityDiffScalar.lean) control $W(p,p+k)-W(p,p)F(k)$ before averaging over $p$. The first-order vanishing compensates for the singularity of the centered derivative divided by the Laplacian. [Translated zero modes](../../Lean/FiniteLevel/ParityDiffGap.lean) are included.
2. Write $R$ for one plus the sum of the three folded integer distances from zero. The [fourth forward difference](../../Lean/FiniteLevel/ParityDiffFourth.lean) of the residual summand without the oscillation is bounded by $C R^{-4}$. This [majorant is summable](../../Lean/FiniteLevel/ParityDiffSummable.lean), uniformly in the side length. [Four summations by parts](../../Lean/FiniteLevel/ParityDiffParts.lean) divide by a fourth power of the nonzero increment $e^{-2\pi i/(8m)}-1$. [Volume normalization](../../Lean/FiniteLevel/ParityDiffNormalization.lean) gives the displayed rates.
3. On even grids, the [half-period permutation](../../Lean/FiniteLevel/ParityMeshTurn.lean) identifies the antiperiodic points with the midpoints of cells covering the integration cube up to a null set. [Quadrature](../../Lean/FiniteLevel/ParityMeshSlope.lean) gives $s_N\to s$ by uniform continuity.
4. [Line matching](../../Lean/FiniteLevel/ParityMeshComparison.lean) gives $n^2 T_N[A_N-s F]\,(n)\to0$. The [scaled Maxwell line is bounded](../../Lean/FiniteLevel/ParityMeshMaxwell.lean) at this same $m$.

Consequently [Grid.regulator_limit](../../Lean/Observables/ParityRegulatorMatch.lean) gives $G_W-M_{m,j}\to0$, and `Grid.wilson_negative` gives $G_W\le-3\eta_g/2$ eventually. The constants may grow with $m$. This is why the mesh limit is taken at each fixed separation. No uniform estimate for the interacting law follows from this argument.
