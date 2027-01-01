# From the interacting clover pair to a Gaussian remainder

**Lean reduces leading-order matching on a small fixed cube to one Gaussian estimate.** Write $P_1(d)$ for the imaginary part of the continuum diagonal–shear pair at level one, with the diagonal clover a positive time $d$ ahead of the shear at the same spatial position. The level-zero answer is exactly zero at every positive coupling. The [fixed-cube theorem](../../Lean/Observables/ParityScalarTarget.lean) proves the following comparison, in the order of choices below,

$$
 \left|d^5 P_1(d)-G_{\mathrm{cen}}+R_G\right|<\varepsilon .
$$

$G_{\mathrm{cen}}$ is the centered Chern–Simons response with the Wilson slope. $R_G$ is the explicit sum of omitted Gaussian contractions in [freeRemainder](../../Lean/Observables/ParityFieldBand.lean). Every allowed common history satisfies the estimate and at least one exists. The proof includes the nonlinear signed integral, its normalization and [all the scalar error tests](#proof-of-the-scalar-tests). The [paper proof](PARITY-PROOF.md) and [formal argument](../../Lean/Matching/ContinuumParity.lean) show that the Gaussian remainder tends to zero on these same histories.

## Scales and quantifiers

Use $g=g_3^2>0$, $z=gd/4$, mesh separation $N_d=d/a$, $\beta=4/(ag)$ and $\alpha=\beta N_d^3$. The two lengths $n,r$ below count earlier integrations. In the [Fourier calculation](ODD-COEFFICIENT.md) the letter $n$ instead counts mesh intervals.

1. Fix a positive scheme parameter and $g$. Lean supplies a sufficiently large odd blocking factor $\ell\ge32$, a scheme and a rule with [curl covariance bounds](GAUSSIAN-TAIL.md#the-covariance-bounds-in-lean).
2. For every sufficiently small positive cube side $L$ and then every sufficiently large positive integer $v$, choose the controls **once**, before the tolerance. The terminal grid has side $16v$.
3. For each $\varepsilon>0$, take the band half-width $b$, first length $n$, second length $r$, short-distance index $u$ and mesh index $w$ successively sufficiently large. Set $d=L/(8v\ell^u)$ and $N_d=2\ell^w$. Thus mesh refinement is at fixed physical separation. Thresholds can depend on the preceding choices.

[fixed_cube_transport](../../Lean/Observables/ParityScalarCube.lean) combines the signed comparison with the covariance bounds. Let $S$ be the lattice version of $d^5P_1$ and $G_W$ the scaled Gaussian response to the full quadratic Wilson phase. [priced_estimate](../../Lean/Observables/ParityFieldWilson.lean) bounds both $|S-G_W+R_G|$ and $|d^5P_1-G_W+R_G|$ under explicit local inequalities. [pricedWilson.centered](../../Lean/Observables/ParityScalarCompare.lean) verifies the inequalities and applies the [regulator limit](../../Lean/Observables/ParityRegulatorMatch.lean) at this geometry to replace $G_W$ by $G_{\mathrm{cen}}$.

## Distinguishing the level and matching the coefficient

* **Sign.** [gaussianComparison.signal](../../Lean/Observables/ParityScalarSignal.lean) needs only one history with $R_G\ge G_{\mathrm{cen}}+\eta$ for some fixed $\eta>0$ at arbitrarily large $b,n,r,u,w$ in that nested order. Then $d^5P_1(d)\le-\eta/2$ at arbitrarily short separations. This implies opposite signs at levels $\pm1$, distinction from pure YM3 at every coupling and positive diagonal and shear autocorrelations. Since $G_{\mathrm{cen}}\le-2\rho$ with $\rho=\mathrm{reserve}(g)>0$, even $R_G\ge-\rho$ suffices. Conversely, in the eventual regime failure of the sign forces **every** history to have $R_G<-\rho$. Exact agreement with pure YM3 would require $R_G$ to approximate the entire negative model response.
* **Magnitude.** [gaussianComparison.match_iff](../../Lean/Observables/ParityScalarCriterion.lean) proves an equivalence. The difference $d^5P_1-G_{\mathrm{cen}}$ is arbitrarily small for all sufficiently large $u$ and then $w$ exactly when, at each tolerance and arbitrarily large $b,n,r$ successively, all sufficiently large $u$ and then $w$ admit one history with $|R_G|\le\varepsilon$. The forward implication even gives the bound for all histories eventually. A single diagonal subsequence of all five indices need not meet these quantifiers.
* **Number.** With that estimate, the [centered-model limit](ODD-COEFFICIENT.md) implies $d^5P_1\to-3g/(32\pi^3)$. [opposite_limits](../../Lean/Matching/FixedCubeMatching.lean) checks the implication for both signs. The older `window_estimates` in the same example is a stronger sufficient hypothesis for simultaneous lattice and continuum estimates.

## The connected update

For a retained angular direction of norm at most one, let $A$ be the corresponding tangent field. Write $L_i$ for the linear minimizing lift and $R_iY$ for the high displacement of a standard Gaussian $Y$ at step $i$. For a quadratic function $f$ put

$$
 D_f=f(R_iY)-f(0),\qquad
 M_f=f(L_iA+R_iY)-f(L_iA)-D_f .
$$

Write $\Delta P(f,g)$ and $\Delta\kappa(h,f,g)$ for the conditional Gaussian covariance and third cumulant at $A$ minus their values at zero. The Gaussian response carries the phase $H$, clovers $X,Y_c$, and three covariances $U,V,W$ for the pairs $(X,Y_c),(H,X),(H,Y_c)$, respectively. Use $H_s$ for the effective signed phase, $U_s$ for the inherited real pair, and $V_s,W_s$ for the two imaginary marked quadratic coefficients with their physical weights.

The [moving coefficient calculation](../../Lean/FiniteLevel/ParityMovingCovariances.lean) and [complex mark expansion](../../Lean/Observables/ParityComplexBound.lean) extract the retained quadratic coefficient after the normalized high integration. In particular the inherited real pair and the two mixed marks contribute even when the bare clovers are real. Let

$$
 \begin{aligned}
 T_{\mathrm{cut}}(h,f,g)&=\sum_{\mathrm{cyclic}}
       \mathrm{Cov}_{\mathrm{cut}}(D_h,M_fM_g),\\
 I_s&=\Delta P(H_s,U_s)+\alpha\Delta P(X,W_s)+\alpha\Delta P(Y_c,V_s).
 \end{aligned}
$$

The [signed moment formula](../../Lean/Observables/ParityMomentFormula.lean) bounds the difference between the newly generated imaginary quadratic coefficient and
$\alpha^2 T_{\mathrm{cut}}(H_s,X,Y_c)+f_i I_s$
by $Cz$. Here $f_i$ is the variance of a normalized coordinate of a radially truncated Gaussian triple. The direct term is fourth order in the high displacement. Its unrestricted version is [exactly](../../Lean/Observables/ParityMomentFree.lean) $\Delta\kappa(H_s,X,Y_c)$. Both normalizing subtractions in the [finite expansion](MATCHING.md#explicit-finite-expansion-for-the-local-test) are used.

## The local error and the second length

The cutoff changes the direct term by at most the [fourth-order bound](../../Lean/Observables/ParityMomentRemoval.lean)

$$
 4e_i (D_i+2Q_i)B_i^2(D_i c_0)^2,\qquad
 e_i=2\sqrt{D_i C_0}\exp(-\eta^2F_i/8),
$$

provided $e_i\le1$. Here $\eta$ is the fixed chart width, $D_i$ the number of high triples, $Q_i$ the [upper bound](../../Lean/Observables/ParityMomentUniform.lean) for the phase coefficient, $B_i$ the leaf weight and $F_i$ the output inverse coupling. This already includes $\alpha^2$. Replacing $f_i$ with $1$ costs at most $C|I_s|/F_i$.

To see why the remaining uncut differences can be estimated, let $\mathcal B_{f}(a,b)=f(a+b)-f(a)-f(b)+f(0)$. Define $B_f(a)$ by applying $R_i$ to the Gaussian coordinate vector representing $Y\mapsto\mathcal B_{f}(a,R_iY)$. With $a=L_i A$ the [contraction identities](../../Lean/Observables/ParityFieldInsertion.lean) give

$$
 \Delta P(f,g)=\mathcal B_{g}(a,B_f(a)),\qquad
 \Delta\kappa(h,f,g)=\sum_{\mathrm{cyclic}}\mathcal B_{h}(B_f(a),B_g(a)).
$$

The equality $\mathcal B_{f}(a,B_g(b))=\mathcal B_{g}(b,B_f(a))$ moves the phase difference to the position with the best estimate. In the angular norm [the effective phase](../../Lean/Observables/ParityFieldProject.lean) gives $O(1/F_i)$, its [difference from the Gaussian phase](../../Lean/Observables/ParityRootCost.lean) gives $O(1/F_i^2)$ per unit input, and [each weighted clover](../../Lean/Observables/ParityFieldMark.lean) gives $O(x_i^3)$, with $x_i=zF_i$. Consequently the [third cumulant difference](../../Lean/Observables/ParityFieldRate.lean), [real pair difference](../../Lean/Observables/ParityFieldPair.lean) and [variance loss](../../Lean/Observables/ParityFieldCost.lean) together cost $O_{x_i}(1/F_i)$. This estimate only needs to be uniform on a finite set of positive $x_i$.

For each $j$ in the band $[w-b,w+b)$ we keep the connected updates $j-n\le i<j$. At such an $i$ go back another $r$ steps. Let $P_0,P_1$ be $\alpha$ times the Gaussian mixed entries $V,W$ at $i-r$, centered at zero and transported to $i$ by the linear lifts alone. Then

$$
 (V_s-\alpha V)+P_0,\quad (W_s-\alpha W)+P_1
$$

after centering have [quadratic bounds](../../Lean/Observables/ParityFieldHistory.lean) of order $C_r z x_i^2+C x_i^3\ell^{-r}$. Dropping $P_0,P_1$ would require a new estimate. Instead [add the Gaussian term](../../Lean/Observables/ParityFieldHalf.lean)

$$
 E_i(A)=\alpha\big(\Delta P(X,P_1)+\Delta P(Y_c,P_0)\big)
$$

to the signed-minus-Gaussian connected update. The corrected update is bounded by $\delta$ on the unit angular box whenever [stepReady](../../Lean/Observables/ParityFieldStep.lean) holds. [Transport these corrections](../../Lean/Observables/ParityFieldRoll.lean) across the last $n$ steps, adding each $E_i$ exactly once. Denote the result at $j$ by $T_{n,j}$. In common coordinates $T_{0,j}=0$ and $T_{k+1,j}=T_{k,j-1}\circ L_{j-1}+E_{j-1}$.

The [full remainder](../../Lean/Observables/ParityFieldBand.lean) has a **plus** sign on this new sum,

$$
 R_G=R^G_{b,n}+\frac1d\sum_{j\in[w-b,w+b)}
   \mathbb E\,T_{n,j}(R_jY).
$$

Here $R^G_{b,n}$ is the [earlier Gaussian remainder](MATCHING.md#the-two-estimates-needed-for-interacting-matching), including the transported old triple, the two old mixed entries, the complement of the band and the terminal integral. The [transport bound](../../Lean/Observables/ParityFieldThrough.lean) and [Gaussian trace bound](../../Lean/Observables/ParityFieldTrace.lean) give an error at most $C_{b,n}\delta$ for the corrected band. The choice of $\delta$ precedes $r$.

## Proof of the scalar tests

[Aligned.price_window](../../Lean/Observables/ParityScalarWindow.lean) proves the tests simultaneously for **every** path. Fix $b,n$, the constants $\gamma,D,K,p$ and any $\delta>0$. For all sufficiently large $r$, then all sufficiently large $u$, every $w\ge b+n+r$ works.

On the required steps $x_i=zF_i=2\ell^{w-i-1}$ belongs to a fixed finite set of positive numbers depending only on $b,n,\ell$. Write $\beta_i=\ell F_i$ for the input inverse coupling and $B=Lg/4$. The [counting argument](../../Lean/Observables/ParityScalarVolume.lean) gives at most $3B^3\beta_i^3$ high triples and $6B^3\beta_i^3$ root indices. For $\beta_i\ge1$ the phase bound is $O(\beta_i^4)$ and the leaf cost is at most $C x_i^3\beta_i$. Using the coarser loss bound $C\beta_i^3 e^{-c\beta_i}$, the [fourth-order charge](../../Lean/Observables/ParityScalarLoss.lean) is at most $C_x\beta_i^{15} e^{-c\beta_i}\le C'_x/\beta_i$ by bounding the sixteenth power times the exponential.

Substitute $1/F_i=z/x_i$ in the [full majorant](../../Lean/Observables/ParityScalarFormula.lean). At fixed $x_i$ it is affine in $z$. Only the transported mixed mark contributes at $z=0$, giving a constant times $(\ell x_i)^3\ell^{-r}$. First take $r$ large enough for this term. Then $z\to0$ with $u$, so the remaining error tends to zero and the input coupling crosses the fixed threshold for removing the cutoff. The [limit proof](../../Lean/Observables/ParityScalarLimit.lean) allows the coefficient of $z$ to depend on $r$. The finite set of $x_i$ makes the conclusion uniform in the mesh.

## The Gaussian estimate

[triangleTest.small](../../Lean/Observables/ParityScalarTriangle.lean) combines the [three-label summation](../../Lean/Observables/ParityScalarSum.lean) with all the limit quantifiers. A pointwise geometric bound with the stated support on one actual remainder per grid would suffice. [WickPartition](../../Lean/Matching/WickPartition.lean) derives the support and multiplicity from [four integral identities](GAUSSIAN-TAIL.md#four-identities-for-the-actual-gaussian-integrals). [WickClosure](../../Lean/Matching/WickClosure.lean) derives those identities from the integrated moments of the actual path. The inputs are proved in [BareHistory](../../Lean/Matching/BareHistory.lean) and [WilsonSpatial](../../Lean/Matching/WilsonSpatial.lean) using [the actual Wilson kernel](../../Lean/Matching/WilsonRegularity.lean). Quantitative detection follows from [fixed_cube_parity](../../Lean/Matching/ContinuumParity.lean). The [centered evaluation](../../Lean/Matching/CenteredValue.lean) then gives the [continuum coefficient](../../Lean/Matching/ContinuumSignature.lean).
