# Wilson histories and actual uncut expectations

On every sufficiently small fixed cube, the construction gives subsequential mean-normalized two-point functions for countably many square sizes and all continuous spatial tests. The same subsequence gives [sharp limits on separated projections](SEPARATION.md). At every integer level the [small-square theorem](../../Lean/Signal/WSignedCubes.lean) gives a strictly positive, time-dependent connected autocorrelation at a fixed position. A [fixed nonzero spatial momentum](SIGNAL.md) also detects time dependence. The [missing measure](DECOMPOSITION.md) describes the remaining difference between the sharp pair and the sum of its fixed modes. Uniqueness, vanishing loss and an infinite-volume mass gap remain open.

The Wilson estimates extend the [conditional construction](../finite-level/WILSON-MARKED-BASE.md). Its proofs use the same torus, signed input and normalized fundamental trace. Two restrictions matter throughout. First a transition has to pass its recorded cut. Then its output has to belong to the saturation of the closed Wilson chart.

## One history carrying all prices

[The common-window theorem](../../Lean/Wilson/WilsonJoint.lean) selects a single setup at each fixed integer level, for sufficiently large odd dilation $\ell$ and any allowed copy count and chart guard. Fix a sufficiently roomy terminal grid $M$ of bounded aspect. For every sufficiently large terminal coupling $\beta$, **every positive depth $n$** has one [recorded schedule](../../Lean/Wilson/WilsonLedger.lean) and [one observed plan](../../Lean/Wilson/WilsonObservation.lean). They retain the angular data, signed laws, link-ball and energy tests, balance and calibration on the same transitions. Coupling at depth $h$ is $\beta_h=\ell^{n-h}\beta$. Loop estimates additionally use a fixed lower threshold on $n$.

Two details make this possible. [Retaining the original tests](../../Lean/Wilson/WilsonNarrow.lean) as part of the selected sequence allows the calibration to use a smaller threshold $r_1$ for free faces and noise. It keeps the original forward acceptance at $r_0\ge r_1$ on those very same fields. [Recalibration](../../Lean/Wilson/WilsonBoth.lean) uses a common larger height for the small-gauge lemma and the unmarked comparison. [The selected range](../../Lean/Wilson/WilsonRange.lean) then supplies a tuned budget in addition to the fixed-grid return bound. No comparison of two independently selected histories occurs.

Let $Z_0$ be the positive uncut normalization and $D_h$ the variation-weighted cost of the first failed step, including accepted outputs outside the Wilson chart. With constants $U>0$, $c>0$ independent of $\beta,n,h$, [the clipped estimate](../../Lean/Wilson/WilsonCharges.lean) gives

```math
 D_h/Z_0 \le U e^{-c\beta_h}.
```

In the code $U$ is `unitPrice` and $c$ is `lossRate`. For an exceptional set $`E_S=\{Y:\mathrm{energy}(Y)>S\}`$, [the normalized terminal bound](../../Lean/Wilson/WilsonNormalize.lean) for $J_n$ holds simultaneously at **every real threshold**

```math
 \frac{1}{Z_0}\int_{E_S}|J_n| \le
 U\exp\left\{\frac{L|M|}{\beta^2}
 -\frac{t_0\beta S - T |M| - \tfrac92\log\beta}{2}\right\}.
```

Here $|M|$ is the site count, $L$ is the budget gradient, $T$ the energy price and $t_0>0$ the moment strength. At positive depth the retained link-ball moment already controls this event, so the threshold may vary with the mesh. The full variation is at most $4Z_0$.


## Contact on the uncut torus

The [single trace](../../Lean/Wilson/WilsonSingle.lean) uses the true Wilson value $\mathrm{tr}(U_C)/2$. Its tilt is the exponential of the within-trace Gram charge $\lambda_C$. For equal-size squares $C,D$, the [pair](../../Lean/Wilson/WilsonLagCompare.lean) is

```math
 P(u)=e^{\lambda_C+\lambda_D}\langle W_C W_D\rangle_{\beta_0,k}.
```

The second contour is a translate of the first in either direction by distance $u$ along the normal axis of period $S$ in fine links. The positive square side $a$ can be as large as half of both in-plane periods. At $u=0$ the two self-charges are still counted separately.

Fix $0<\theta<1$. The same schedule controls every such choice, for all sufficiently large $\beta$ at fixed $M$ and all positive depths beyond a fixed index. In particular, [discounting](../../Lean/Wilson/WilsonAdmissible.lean) bounds the total accrued first-failure price by $E=U e^{-c\beta}$. [Matched charges](../../Lean/Wilson/WilsonPairMatch.lean) keep $S$ and the translate in the **original fine lattice** for every prefix. Short prefixes are charged directly for both incoming factors. Longer prefixes use the separated bound through to the last good output. Put $R=S/(u+1)$. For $0\le 2u\le S$, [the comparison](../../Lean/Wilson/WilsonLagCompare.lean) and [the majorant](../../Lean/Wilson/WilsonLagBound.lean) give

```math
 |P(u)-P_{\rm tube}(u)|\le e^\theta E R^\theta,\qquad
 |P(u)|\le (4+E)e^\theta R^\theta .
```

The tube integral includes every preceding acceptance and the terminal Wilson chart. For any $b\ge 0$ with $2(b-1)\le S$, [summing both bounds](../../Lean/Wilson/WilsonLagWindow.lean) replaces $R^\theta$ by $(b/S)^{1-\theta}/(1-\theta)$ in the averages $S^{-1}\sum_{u=0}^{b-1}|\cdot|$. [The common-window conclusion](../../Lean/Wilson/WilsonContact.lean) absorbs $E\le1$ for large enough $\beta$. Thus these uncut absolute averages vanish on every family with $b/S\to0$. This rules out a contact mass in time averages, without a pointwise assertion at coincident times.

## Deterministic control and an area bound

[The word estimate](../../Lean/Wilson/WilsonWord.lean) telescopes the *ordered* matrix product. For $U\in SU(2)$ one has $`|1-\tfrac12\mathrm{tr}\,U|=\tfrac12\|U-I\|_{\rm op}^2`$. The last incoming price bounds every lifted link entry at an angular point $v$ by $`\|v\|w/\ell^{n-1}`$ away from the identity, where $w$ is the common slot budget. [The resulting quadratic estimate](../../Lean/Wilson/WilsonStation.lean) for any covered contour of length $m$ is

```math
 |1-W_C(\mathrm{back}(\exp_t v))|
 \le \tfrac12\big(4m\|v\| w/\ell^{n-1}\big)^2.
```

The extra factor $\ell$ against $\ell^{-n}$ allows the last step to have only a contraction estimate. [The noise bound](../../Lean/Wilson/WilsonCalmNoise.lean) is $e^\theta-1$. Together they supply [the deterministic test](../../Lean/Wilson/WilsonCalmBall.lean) whenever the good outputs have representatives of the prescribed radius.

Write the terminal scale as $h$, with $\min_i M_i\ge 8h+2$. [The inverse-chart bound](../../Lean/Wilson/WilsonAngle.lean) is linear in the operator distance near the unit link. The small gauge theorem at length $h$ then gives [genuine representatives](../../Lean/Wilson/WilsonBall.lean) of norm at most $L/h$ outside the event $\mathrm{energy}(Y)>\Lambda^2/(4h^4)$, for fixed positive $L,\Lambda$. This step allows nontrivial winding holonomies. It requires no stationary solution to be flat-preserving.

[The period theorem](../../Lean/Wilson/WilsonPeriod.lean) now has the following quantifiers. There is an $A>0$ depending on the common setup. Fix any aspect budget $P$. For every sufficiently large $h$, every $M$ as above with $|M|\le P(2h)^3$, any $\varepsilon>0$, any $0<\theta<1$, every sufficiently large $\beta$ and all positive depths $n$ beyond the setup threshold, the same history gives the contact bounds above and

```math
 |e^{\lambda_C}\langle W_C\rangle-1|
 \le \varepsilon+A\left(\frac{a}{h\ell^n}\right)^2
```

for **every** allowed square, basepoint and pair of directions. Here $A=2(16Lw\ell)^2$. The required $\beta$ depends on $M,h,\varepsilon,\theta$, so this theorem concerns sufficiently small physical tori.

## A continuum two-point function in an intrinsic normalization

Fix a nonnegative integer level $k$. Take a sufficiently large odd dilation $\ell$. For arbitrarily large even shapes $M$ satisfying the aspect and room bounds above, choose a sufficiently large **fixed** $\beta$. At depth $n$, use $N=\ell^n M$ and $\beta_0=\ell^n\beta$. Take an ordinary spatial square at time zero with side $a_n=\lfloor s h\ell^n\rfloor$. Its side in coupling units tends to $s h/\beta>0$. For $u$ time links write

```math
 R_n(u)=\frac{\langle W_0 W_u\rangle_{\beta_0,k}}
 {\langle W_0\rangle_{\beta_0,k}\langle W_u\rangle_{\beta_0,k}}.
```

The denominator is nonzero at all large depths for any fixed $s$ in a setup interval $(0,t_*]$. [Canceling the two tilt factors](../../Lean/Wilson/WilsonIntrinsic.lean) is exact even when they differ. Single-trace control at $\varepsilon=1/4$ makes each tilted denominator at least $1/2$ in modulus. [The intrinsic bound](../../Lean/Wilson/WilsonSmallSide.lean) is $20e^\theta(S/(u+1))^\theta$ for $0\le 2u\le S=N_2$. These statements use the original uncut integrals.

[The existence theorem](../../Lean/Wilson/WilsonSelection.lean) has no remaining price, chart or regularity hypotheses. [The common subsequence](../../Lean/Wilson/WilsonRefinement.lean) applies simultaneously to an arbitrary countable family of allowed side parameters. On this subsequence, for every family of integers with $u_n/S_n\to q\in(0,1)$ one has $R_n(u_n)\to G_s(q)$. [The limiting properties](../../Lean/Wilson/WilsonRidgeOS.lean) include continuity, $G_s(q)=G_s(1-q)$, $G_s(q)\ge1$, and positive semidefiniteness of every matrix

```math
 [G_s(q_i+q_j)-1]_{i,j}\quad (0<q_i<1/2).
```

The finite proof uses [both reflection parities with the vacuum](../../Lean/Wilson/WilsonRidgeRP.lean), [exact translations](../../Lean/Wilson/WilsonDated.lean) and [a secant bound](../../Lean/Wilson/WilsonRidgeScale.lean). [Contact convergence](../../Lean/Wilson/WilsonContactLimit.lean) holds in $L^1(0,1)$ for the entire staircase $R_n(\lfloor q S_n\rfloor)$. Its [integrable majorant](../../Lean/Wilson/WilsonStepKernel.lean) is $20 e^\theta(q^{-\theta}+(1-q)^{-\theta})$. This controls all bounded time weights, including those nonzero at contact. The centered limit can still vanish.

## Positive thermal spectrum

[The fixed-level cube](../../Lean/Wilson/WilsonCubicPeriod.lean) has a simple choice of physical units. For each $k\in\mathbb N$ there are an odd $\ell\ge32$ and $`0<t_*\le1`$. For every $`0<\theta<1`$ there exist $h\ge1$ and $r>0$. **Every** fixed physical period $`0<z\le r`$ then works with $M_i=10h$ and $\beta=10h/z$. Each fixed side parameter $`0<s\le t_*`$ gives a physical side tending to $sz/10$. The checked sufficient range stops below the previously targeted side $z/8$. [A separate paper argument](FLAT.md) extends the denominator bound and resulting ratio construction through $z/2$, including $z/8$. It also gives a bare-mean lower bound in the checked range. The argument awaits independent review. The exact perimeter power and whole-sequence convergence remain open.

[The joint result](../../Lean/Wilson/WilsonCubicSpectrum.lean) gives the preceding subsequential limits and a finite positive measure $\mu_s$ for each such side. It has no atom at $0$ and integrates $x^t$ for every $t>-1/2$. The [spectral formula](../../Lean/Wilson/WilsonMomentSpectral.lean) is

```math
 G_s(q)-1=\tfrac12\int_{(0,1]}
 \left(x^{q-1/2}+x^{1/2-q}\right)d\mu_s(x),\qquad 0<q<1.
```

Its mass equals $G_s(1/2)-1$. [The finite quadrature](../../Lean/Wilson/WilsonMomentAtoms.lean) uses a positive Hankel shift on an interior mesh, including singular Gram matrices. [Folding at the midpoint](../../Lean/Wilson/WilsonMomentMesh.lean) and [positive tilts](../../Lean/Wilson/WilsonMomentPresent.lean) give a common law and retain control of the growing branch. The possible atom at $1$ measures stationary connected weight. The [sharp activity result](../../Lean/Signal/WSignedActivity.lean) gives strictly positive mass on $0<x<1$ for the selected small squares. The support may still approach $1$.

[Analytic continuation](../../Lean/Wilson/WilsonMomentStrip.lean) of the two signs of $\log x$ yields [uniqueness of the measure](../../Lean/Wilson/WilsonMomentUnique.lean) given samples at any set accumulating in the open real interval. Each profile is [real analytic](../../Lean/Wilson/WilsonMomentAnalytic.lean). At any two lags with distinct distances from $1/2$, [strict increase away from the midpoint](../../Lean/Wilson/WilsonMomentAlive.lean) holds exactly when $`\mu_s\{x<1\}>0`$. This criterion concerns energy differences on the thermal circle. A nonzero connected value at one interior lag already implies positivity of the connected value at every interior lag. A stationary signal can also satisfy this weaker condition.

## Joint Wilson insertions

[The simultaneous matrix theorem](../../Lean/Wilson/WilsonMixedSquares.lean) strengthens the extraction. Take a countable family of side parameters $s_p$. Form $W_{pq}(t)$ from the ratio with side $s_p$ at date $t$ and side $s_q$ at date zero. [All these complex mixed entries](../../Lean/Wilson/WilsonMixedJoint.lean) converge on one subsequence with the same arbitrary rounding rule, the same majorant and the same strong $L^1$ contact convergence. They obey $W_{pq}(1-t)=W_{qp}(t)=\overline{W_{pq}(t)}$. [The centered Gram matrix](../../Lean/Wilson/WilsonMixedWall.lean) with entries $W_{p_i p_j}(t_i+t_j)-1$ is positive semidefinite for arbitrary labels and $0<t_i<1/2$. The key estimate uses [a common early date](../../Lean/Wilson/WilsonMixedDifference.lean) to bound the mixed difference by the two diagonal profiles. [The resulting modulus](../../Lean/Wilson/WilsonMixedSlab.lean) holds before extraction.

[Spatial anchors](../../Lean/Wilson/WilsonPlaceMatrix.lean) can also vary arbitrarily at each depth, as can positive sizes eventually within the setup bound for each label. [Exact displacement covariance](../../Lean/Wilson/WilsonPlaceMove.lean) passes through whenever the displacement and the two side lengths match eventually on the mesh. A limit for all spatial rounding conventions together remains open.

[Every finite complex combination](../../Lean/Wilson/WilsonArrayLaw.lean) of the centered insertions has its own finite positive bilateral Laplace law. This uses the [directed quadrature](../../Lean/Wilson/WilsonArrayTwoLaws.lean) with separate signs of the energy. The [polarized measures](../../Lean/Wilson/WilsonArrayMeasure.lean) form a [unique array](../../Lean/Wilson/WilsonArrayPin.lean) $M_{pq}$ of complex measures on $\mathbb R$ with

```math
 W_{pq}(1/2+t)-1=\int_{\mathbb R} e^{t E}\,dM_{pq}(E),\qquad |t|<1/2.
```

Every [Borel window](../../Lean/Wilson/WilsonArrayWindow.lean) gives a positive semidefinite matrix, and [energy reversal](../../Lean/Wilson/WilsonArrayReverse.lean) transposes the array. The variable $E$ includes the physical period. The operator interpretation uses differences of energies.

## Thermal space of the centered two-point functions

Use $K_{pq}(z)$ for the [analytic continuation](../../Lean/Wilson/WilsonArrayKernel.lean) of $W_{pq}(1/2+z)-1$. On the half strip $|\Re z|<1/4$ [positivity](../../Lean/Wilson/WilsonEnergyWall.lean) at mixed complex arguments gives [a total family](../../Lean/Wilson/WilsonSpaceHilbert.lean) of Wilson states $\psi_p(z)$ with

```math
 \langle\psi_q(w),\psi_p(z)\rangle=K_{pq}(z+\bar w).
```

This uses a common finite partition of the energy axis for every matrix entry. Each vector is [holomorphic](../../Lean/Wilson/WilsonSpaceVector.lean), and [real-time evolution](../../Lean/Wilson/WilsonSpaceStrong.lean) satisfies $U(t)\psi_p(z)=\psi_p(z+it)$. This is a strongly continuous group of unitaries. [Real-time translates](../../Lean/Wilson/WilsonSpaceOrbits.lean) of the midpoint states for times in any neighborhood of zero have dense linear span. [The self-adjoint generator](../../Lean/Wilson/WilsonSpaceStone.lean) uses $U'(0)=iH$ on its domain and satisfies $H\psi_p(z)=\psi'_p(z)$.

The regularized states span a [graph core](../../Lean/Wilson/WilsonSpaceClosure.lean). As soon as one diagonal profile is active, the generator takes [both signs](../../Lean/Wilson/WilsonSpaceWitness.lean) in quadratic forms. This is the thermal generator, with no conclusion about a positive vacuum Hamiltonian.

For $0<t<1$, put $v_p(t)=\psi_p((t-1/2)/2)$. Its squared norm is $\Re W_{pp}(t)-1$. The [bounded smearing operator](../../Lean/Wilson/WilsonSpacePacketOperator.lean) $S_p:L^2(0,1)\to E$ integrates $f(t)v_p(t)$, even for weights meeting both contacts.

[The adjoints](../../Lean/Wilson/WilsonSpacePacketAdjoint.lean) measure the actual interior overlaps almost everywhere. The $S_p$ have [jointly total ranges](../../Lean/Wilson/WilsonSpacePacketTotal.lean) and satisfy the [Hilbert–Schmidt bound](../../Lean/Wilson/WilsonSpacePacketBessel.lean) $`\sum_i\|S_p^*e_i\|^2\le\int_0^1(\Re W_{pp}(t)-1)\,dt`$ for any finite orthonormal family.

With $S$ fine time links, round the two half-circle dates separately. The finite uncut kernel is

```math
 K_n^{pq}(s,t)=R_n^{pq}(\lfloor sS/2\rfloor+\lfloor tS/2\rfloor)-1
 \ \longrightarrow\ W_{pq}((s+t)/2)-1.
```

[Convergence](../../Lean/Wilson/WilsonSpacePacketLimits.lean) holds in $L^2((0,1)^2)$ and also after integrating along the diagonal. The essential estimate bounds $|K_n^{pq}|^2$ by a [product](../../Lean/Wilson/WilsonSpacePacketCorners.lean) of two integrable contact prices, one per date. Consequently [the microscopic pairings](../../Lean/Wilson/WilsonSpacePacketUniform.lean) against $\bar f(s)j(t)$ converge to $\langle S_q f,S_p j\rangle$ uniformly on the unit balls in $L^2$.

A [finite test](../../Lean/Wilson/WilsonSpacePacketWitness.lean) for activity on the selected subsequence is

```math
 \Re\left(\int_0^1 K_n^{pp}(t,t)\,dt - K_n^{pp}(1/2,1/2)\right).
```

It has an eventual strictly positive uniform lower bound exactly when the limiting spectral measure is active. The [nonvanishing argument](VISIBILITY.md) gives activity for the selected small square. Other labels still require a lower bound.

## Sharp spatial translations

For a square of given side at each depth, let $K_n(v)$ be the centered self-pair at separation $\lfloor S_n/2\rfloor$ and spatial displacement $v$ in the finite slice $B_n$. The [spatial covariance](../../Lean/Wilson/WilsonSpacePlaceBlock.lean) is positive definite at every time. In particular,

```math
 w_n(\chi)=|B_n|^{-1}\sum_{v\in B_n}\chi(v)K_n(v)\ \ge 0,\qquad
 \sum_\chi w_n(\chi)=K_n(0).
```

These [exact character identities](../../Lean/Wilson/WilsonSpacePlaceInvert.lean) have [bounded total mass](../../Lean/Wilson/WilsonSpacePlaceBudget.lean).

The [criterion](../../Lean/Wilson/WilsonSpacePlaceCriterion.lean) for insensitivity to spatial shifts $o(L_j)$ along each axis of length $L_j$ is

```math
 \lim_{R\to\infty}\limsup_n \sum_{\chi:\ L_j|\chi(e_j)-1|>R} w_n(\chi)=0\qquad(j=0,1).
```

This is an equivalence. The resulting regularity holds for every interior time sequence, on every subsequence, against any other insertion in the same price class. For necessity, an [average along a short segment](../../Lean/Wilson/WilsonSpacePlaceGeometric.lean) detects all frequencies above the inverse segment length. For sufficiency, vanishing antipodal loss means equality of the corresponding midpoint vectors on each extracted limit. [Real-time propagation and analytic continuation](../../Lean/Wilson/WilsonSpacePlaceRigid.lean) give equality throughout the strip. [Subsequence compactness](../../Lean/Wilson/WilsonSpacePlaceSwap.lean) then removes the extraction from the difference. The uniform tail condition itself is open.

## Spatial mixtures without a momentum hypothesis

The [fixed-period construction](../../Lean/Wilson/WilsonSpaceBlendSmall.lean) also works for any countable list of complex spatial weights $f_{n,p}$ with $\sum_v |f_{n,p}(v)|\le 1$ eventually per label. Replace $W_{pq}-1$ on the mesh by the centered two-point function summed against $f_{n,p}(v)\overline{f_{n,q}(w)}$. Joint [positivity](../../Lean/Wilson/WilsonSpaceBlendCenter.lean), [strong contact convergence](../../Lean/Wilson/WilsonSpaceBlendIntegral.lean), [uniform spacetime pairings](../../Lean/Wilson/WilsonSpaceBlendPair.lean) and [Hilbert reconstruction](../../Lean/Wilson/WilsonSpaceBlendSpace.lean) all hold on one subsequence. The added constant $1$ in the mesh formula only serves to keep the centering convention. Point masses and arbitrary sequences of normalized spatial Fourier characters fit the same construction. Distinct momentum labels are [exactly orthogonal](../../Lean/Wilson/WilsonSpaceBlendSignals.lean) when their characters eventually differ.

[The all-tests theorem](../../Lean/Wilson/WilsonSpaceTorusPeriod.lean) chooses one subsequence for a countable choice of physical sides **before** choosing either continuous spatial test. A test in the unit ball of $C((\mathbb R/\mathbb Z)^2)$ is sampled at the normalized lattice sites with weights divided by the number of sites. [Approximants](../../Lean/Wilson/WilsonSpaceTorusMoving.lean) converging in discrete $\ell^1$ give the same result. This includes [moving tests](../../Lean/Wilson/WilsonSpaceTorusPoles.lean) and arbitrary sequences of mesh translations converging to a fixed translation on the physical torus. The response is invariant under common shifts. Rescaling by the sup norms extends the centered pairing from the two unit balls to arbitrary continuous tests. No momentum-tightness condition enters.

All test windows have [vectors in one thermal space](../../Lean/Wilson/WilsonSpaceTorusGram.lean), obtained from a countable dense stock. The full spatial two-torus acts by a [strongly continuous](../../Lean/Wilson/WilsonSpaceTorusContinuity.lean) [unitary representation](../../Lean/Wilson/WilsonSpaceTorusGroup.lean).

The spatial action $T(y)$ sends a window $f(x)$ to $f(x+y)$. It [commutes with real time](../../Lean/Wilson/WilsonSpaceCommuteSpatial.lean) and [preserves the generator graph](../../Lean/Wilson/WilsonSpaceCommuteStone.lean).

## Exactly what spatial smearing can lose

[The joint extraction](../../Lean/Wilson/WilsonSpaceLossPeriod.lean) keeps one sharp anchor at the spatial origin for each square size on that same family of small physical tori. The thermal space of the continuous tests [embeds isometrically](../../Lean/Wilson/WilsonSpaceSourceIsometry.lean) in the enlarged space. Write each sharp vector as $J\eta_p(t)+e_p(t)$, with $J$ this inclusion and $e_p(t)$ orthogonal to its range. Both sectors are [invariant in real time](../../Lean/Wilson/WilsonSpaceSplitProjection.lean) and [reduce the generator](../../Lean/Wilson/WilsonSpaceSplitGraph.lean). For Haar probability $dy$ the [exact test vector](../../Lean/Wilson/WilsonSpaceSourcePoint.lean) is

```math
 v_{p,f}(t)=\int f(y)T(-y)\eta_p(t)\,dy .
```

In particular $\eta_p(t)=0$ exactly when [all the continuous spatial tests vanish](../../Lean/Wilson/WilsonSpaceSplitCriterion.lean) at that label and date.

At **every** interior lag $t$, use the same $w_n$ as above but at any lattice rounding with date fraction tending to $t$. Set $m_n(\chi)=\max_{j=0,1} L_j|\chi(e_j)-1|$. [The two power sums](../../Lean/Wilson/WilsonSpaceLossIdentity.lean) satisfy

```math
 \lim_{R\to\infty}\limsup_n
 \left|\sum_{m_n(\chi)\le R} w_n(\chi)-\|\eta_p(t)\|^2\right|
 =
 \lim_{R\to\infty}\limsup_n
 \left|\sum_{m_n(\chi)>R} w_n(\chi)-\|e_p(t)\|^2\right|=0 .
```

For each tolerance these conclusions hold for all sufficiently large fixed $R$, then all sufficiently fine meshes on the joint subsequence. There is no simultaneous estimate for arbitrary growth of $R$ with refinement. [Localized positive windows](../../Lean/Wilson/WilsonSpaceLossLow.lean) pass every bounded band. [Uniform continuity of each fixed window](../../Lean/Wilson/WilsonSpaceLossDetector.lean) suppresses the sufficiently high bands. These give opposite bounds on the escaped mass. Vanishing of either vector at one interior date [propagates to every date](../../Lean/Wilson/WilsonSpaceSplitHolomorphic.lean).

For fixed labels $p,q$, half-circle parameters $s,t$ in a compact subset of $(0,1)$ and **any** two mesh sites, write $a$ for their normalized difference, first minus second. Here $K_n^{pq}$ denotes the centered ratio at $\lfloor S_n(s+t)/2\rfloor$ links with that displacement. [The uniform bound](../../Lean/Wilson/WilsonSpaceCompactSharp.lean) is

```math
 \left|K_n^{pq}-\langle\eta_q(s),T(-a)\eta_p(t)\rangle\right|
 \le \|e_q(s)\|\,\|e_p(t)\|+o(1).
```

[The error is attained](../../Lean/Wilson/WilsonSpaceCompactAttain.lean) for equal labels, equal dates and zero displacement. Proving momentum tightness for **either** label removes the full error. For time arguments rounded in any other way with the same limiting fraction and convergent offsets, [the sequential bound](../../Lean/Wilson/WilsonSpaceOffsetExact.lean) gives the same disk.

A direct remaining **sharp-position test** uses only midpoint pairs. For $d_j=\lfloor\delta L_j\rfloor+1$, bound

```math
 A_{n,j}(\delta)=d_j^{-1}\sum_{b=0}^{d_j-1}\Re\{K_n(0)-K_n(b e_j)\}.
```

The [finite detection bound](../../Lean/Wilson/WilsonSpacePlaceGeometric.lean) controls the axis tail above $4/\delta$ by $2A_{n,j}(\delta)$. Thus $\lim_{\delta\downarrow0}\limsup_n A_{n,j}(\delta)=0$ on both axes suffices. This estimate remains open. Neither this test nor the ratio construction gives a lower bound on the unnormalized continuum single trace.

### A visible mode in the actual integral

Fix the side fraction sufficiently small, then fix a sufficiently small period. The [common-plan expansion and trial lower bound](SIGNAL.md) give a fixed nonzero spatial mode whose connected response changes between two interior lags. [The proof for the sharp square](VISIBILITY.md) transfers the variation back to the original spatial position. These results use the uncut determinant law and the same normalization as above.

### Interpretation in the translation representation

The [norm expansion and Parseval identity](../../Lean/Signal/WSignedParseval.lean) and the [mixed kernel series](../../Lean/Signal/WSignedSeries.lean) are formalized. The explicit frequency cutoff comparison, the general test formula and the transfer example below are paper deductions. For each fixed $m\in\mathbb Z^2$ put $f_m(y)=e^{2\pi i m\cdot y}$ and $`\chi_{n,m}=f_m\circ\mathrm{chart}_n`$. The [finite mode identity](../../Lean/Wilson/WilsonSpaceBlendSignals.lean) and the continuous-test limit give

```math
 w_n(\chi_{n,m},t)\to C_m(t)=\|P_m\eta_p(t)\|^2,\qquad
 P_m\xi=\int f_m(y)T(-y)\xi\,dy .
```

Haar translation and inversion give $T(y)P_m=f_m(y)P_m$ and $P_m^*=P_m$. Character orthogonality then gives $P_mP_j=\mathbf1_{m=j}P_m$. For the representative $-L_j/2<m_j\le L_j/2$,

```math
 4\|m\|_\infty\le m_n(\chi_{n,m})=\max_j 2L_j|\sin(\pi m_j/L_j)|\le2\pi\|m\|_\infty .
```

A fixed cutoff therefore contains only finitely many possible integer modes. On refining cubes it eventually contains exactly those with $`2\pi\|m\|_\infty\le R`$, including equality. The [projection calculation](DECOMPOSITION.md) gives $`\sum_m C_m(t)=\|\eta_p(t)\|^2`$. Consequently $\eta_p(t)=\sum_m P_m\eta_p(t)$ in norm. Taking $`\widehat f(m)=\int f(y)\overline{f_m(y)}\,dy`$ in the bounded window integral yields $`\|v_{p,f}(t)\|^2=\sum_m|\widehat f(m)|^2 C_m(t)`$. A continuous spatial test with nonconstant diagonal time response exists for this label exactly when some fixed physical mode has a nonconstant response.

### The role of the interacting estimate

The following example shows why a time-dependent sharp pair alone need not produce a fixed spatial mode. At each spatial site take an independent periodic two-state chain with transition matrix $P_+ + e^{-E/S_n}P_-$, where $E>0$ and $P_\pm$ project onto $(1,\pm 1)$. Observe $c_n(1+\alpha\sigma)$ with $\sigma=\pm1$, $0<\alpha<1$ and $0<c_n\le(1+\alpha)^{-1}$. The single mean is $c_n$. Multiplication by $\sigma$ swaps the two eigenvectors. Taking the periodic trace and dividing by $1+e^{-E}$ gives the centered self-ratio at $0\le u\le S_n$

```math
 \mathbf1_{v=0}\,\alpha^2\frac{\cosh(E(u/S_n-1/2))}{\cosh(E/2)}.
```

This kernel is bounded and reflection positive for either time parity by its two positive exponential terms. The sharp limit is active. Yet each character has only $1/|B_n|$ of the mass, so the variance of any fixed unit-ball window is at most $\alpha^2/|B_n|$ and vanishes in the limit. Also $c_n$ can tend to zero arbitrarily fast without affecting the ratio. This example concerns the transfer criteria alone and is separate from the YM–CS integral. The [Wilson trial estimate](../../Lean/Signal/WSignalMean.lean) supplies extra information about the YM–CS integral that rules out this behavior for the selected small squares.

[A second paper argument](MOMENTUM.md) gives an exact small-box loss formula and a weaker criterion for spatial mean-square convergence. In the midpoint test replace the **sum** of escaped powers by their **maximum**. After one further extraction the mean-square error equals the sum of squared limiting coefficients along drifting individual modes. Diffuse escaped power, as in the independent-site example, contributes no such error. Neither the maximum nor the sum has yet been shown to vanish for YM–CS.

## Scope

[The decay thresholds](../../Lean/Wilson/WilsonDiscount.lean) hold at fixed grid and fixed positive terminal energy threshold. They may depend on the grid. The bounds use no continuum or thermal uniqueness premise. Keeping $\beta$ fixed as $n$ tends to infinity keeps the side lengths $M_i/\beta$ fixed up to the coupling convention. Convergence of the whole sequence and a uniform regime for prescribed periods as $M$ increases need additional arguments.
