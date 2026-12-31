# Propagating the connected clover field at level one

**What is proved.** At fixed positive separation the [normalized expectation of the first connected field](#integrating-the-first-connected-field) tends to zero with the mesh. Lean follows this field and both individual clovers through every remaining integration. For a prescribed absolute error, [`Grid.finite_history`](../../Lean/Observables/ParityLagLimit.lean) reduces the scaled continuum correlation to a fixed number of scales and a fixed number of earlier source increments at each scale. The later [continuum proof](PARITY-PROOF.md) establishes the strict signs using two history lengths and the [common signed comparison](FIELD-MATCHING.md).

## From two clovers to three fields

Use the [level-one test](PARITY.md) on a cube of side $L$ with $g=g_3^2>0$. The marks start at $\phi_{0,0}=d^3Q_{00}$ and $\phi_{0,1}=d^3Q_{01}$ at the two sites separated by $d$. The initial connected field is $\psi_0=0$. At each step $i$ let $E_i(f\mid V)$ denote the normalized, restricted conditional integral at coarse configuration $V$. Covariance is bilinear, with no complex conjugation.

The first output is known **on the whole reentry region** of the coarse chart. Specifically, [`Linked.first_exact`](../../Lean/FiniteLevel/JetLawTrace.lean) gives

```math
\psi_1(V)=\mathrm{Cov}_0(\phi_{0,0},\phi_{0,1}\mid V)
          -\mathrm{Cov}_0(\phi_{0,0},\phi_{0,1}\mid 1).
```

The term subtracted here goes into the scalar correlation. The remaining function contributes again when the next field is integrated. In particular, estimating the covariance only at the identity would miss a term.

The [successor fields](../../Lean/FiniteLevel/JetCarryGrow.lean) obey the following recursion on each reentry region.

```math
\begin{aligned}
\phi_{i+1,j}(V)&=E_i(\phi_{i,j}\mid V),\\
H_i(V)&=E_i(\psi_i\mid V)+\mathrm{Cov}_i(\phi_{i,0},\phi_{i,1}\mid V),\\
\psi_{i+1}(V)&=H_i(V)-H_i(1).
\end{aligned}
```

Since $\psi_i(1)=0$, the [conditional integral](../../Lean/FiniteLevel/JetCarryConnected.lean) of $\psi_i+\phi_{i,0}\phi_{i,1}$ is exactly $H_i(1)+\psi_{i+1}(V)+\phi_{i+1,0}(V)\phi_{i+1,1}(V)$. This accounts for each scalar subtraction once. [`start_law` and `next_law`](../../Lean/FiniteLevel/JetLawTrace.lean) identify the first input with the microscopic law and each succeeding one with the restricted output of its predecessor. The [transport estimate](../../Lean/FiniteLevel/JetCarryTransport.lean) controls the rejected configurations separately when comparing to the unrestricted integral.

## A common family of grids

For any positive flow parameter and coupling, [`Grid.full_histories`](../../Lean/Observables/ParityCarryTheorem.lean) supplies one blocking scheme with factor $\ell\ge32$. For all sufficiently small positive $L$ and then sufficiently large integers $v$, the [same controls](../../Lean/Observables/ParityCarryFamily.lean) work for all $u,w\ge0$ with $u+w>0$. Set

```math
m=v\ell^u,\qquad j+1=\ell^w,\qquad d=\frac{L}{8m},\qquad
a=\frac{d}{2\ell^w},\qquad z=\frac{gd}{4}.
```

There are $u+w$ steps. Write $\beta_i$ for the input coupling and $F_i=\beta_i/\ell$ for the output coupling. The separation in output mesh units is $x_i=zF_i=2\ell^{w-i-1}$. We refine the mesh by increasing $w$ **at fixed $u$**, so $d$ stays positive. Increasing $u$ selects shorter physical separations.

The unrestricted expectation $Z$ of the product of the two initial marks includes division by the partition function. We estimate

```math
W^{\mathrm{full}}_{m,j}=\frac{\mathrm{Im}\,Z}{d}
=d^5\,\mathrm{Im}\,C_{1,a}(d)
\ \longrightarrow\ d^5 P_1(d)
\quad (w\to\infty).
```

## Integrating the first connected field

The full coarse integral matters even when a field is small pointwise. A complex law can have a large ratio of absolute mass to partition function. The following estimate uses the remaining integrations to control the **normalized expectation**.

Write $F$ for the first output coupling, $D_0=H_0(1)$, and $\langle\cdot\rangle_1$ for expectation in the unrestricted coarse law. Put $B_1=\langle\psi_1\rangle_1$ and $A_1=\langle\phi_{1,0}\phi_{1,1}\rangle_1$. This is the expectation of a product of conditional means at the **same** coarse configuration. The marks and connected field use bounded extensions away from the reentry region.

[`Grid.integrated_first`](../../Lean/Observables/ParityFirstResult.lean) gives such first steps for all the grids above with at least one microscopic step. Its variable $w$ counts the remaining microscopic steps, so the total microscopic depth in that statement is $w+1$. For fixed $u$ and each integer $N\ge0$, all sufficiently fine meshes obey the [three estimates](../../Lean/Observables/ParityFirstPrice.lean)

```math
|B_1|\le C_{\mathrm{back}}\frac{z^3}{F^{3N+2}},\qquad
|D_0|\le 2D\frac{z^3}{F^{3N+2}},\qquad
|Z-A_1|\le \frac{C_N}{F^{3N+2}} .
```

These bounds apply to the complex values. In particular, $\mathrm{Im}\,A_1/d\to d^5P_1(d)$ for every permitted sequence of these first steps. The comparison includes the cutoff error. A [separate Lean example](FIRST-COARSE-LIMIT.md) proves uniformity even for varying separations along the sequences used in the short-distance analysis. The sign of the imaginary part of $A_1$ is still unknown.

The proof uses the factor $e^{-czF}$ in the analytic bound for $\psi_1$. At fixed $z>0$ the [exponential estimate](../../Lean/FiniteLevel/JetFirstGain.lean) eventually allows us to use the smaller weight parameter $z/F^{N+2}$ in the one-point estimate. This change concerns the bound alone. We use the [same ladder and laws](../../Lean/FiniteLevel/JetFirstScale.lean). The [backward estimate](../../Lean/FiniteLevel/JetFirstEstimate.lean) then gives $F((z/F^{N+2})F)^3=z^3/F^{3N+2}$ up to a fixed constant. The [remaining error](../../Lean/FiniteLevel/JetFirstCost.lean) uses the exponential cutoff estimate.

This explains why the first connected field can be omitted **in this limit**. At a step with $zF$ of order one the same argument no longer gives an arbitrarily small error. The following estimates keep the connected field through those steps.

## Why older contributions decay

[`Runs`](../../Lean/FiniteLevel/JetCarryArc.lean) bounds the analytic size of a field modulo constants along **every** admissible remaining sequence of stationary lifts. A contribution transported through $n$ lifts gains $\ell^{-4n}$. The constant in the interval estimate is charged when the contribution enters. This avoids multiplying it at each intermediate step.

Compare the two marks with [real marks transported by stationary lift](../../Lean/FiniteLevel/JetStationaryChain.lean). For the connected field, [the real reference](../../Lean/FiniteLevel/JetStationaryTrack.lean) also acquires a new source. It is the real part of the conditional covariance of the reference marks under the actual law, centered at the identity. The reference starts at zero.

| Field | Analytic size at input coupling $\beta$ | Size of difference from real reference |
| --- | --- | --- |
| Each mark | $O(\beta(z\beta)^3)$ | $O((z\beta)^3)$ |
| Connected field | $O(\beta(z\beta)^3 e^{-cz\beta})$ | $O((z\beta)^3 e^{-cz\beta})$ |

The [full sizes](../../Lean/FiniteLevel/JetCarryFusion.lean) and [difference estimates](../../Lean/FiniteLevel/JetShadeSizes.lean) have constants independent of $u,w$. The missing factor of $\beta$ in the last column matters. At $n$ steps earlier the coupling was $\ell^n\beta$, so the older difference carried by stationary lift costs at most a constant times

```math
\ell^{-4n}(z\ell^n\beta)^3=\ell^{-n}(z\beta)^3.
```

The [connected estimate](../../Lean/FiniteLevel/JetLagPrice.lean) also keeps the exponential. [Summing the error](../../Lean/FiniteLevel/JetLagSum.lean) makes it possible to omit the transported older difference from the odd response, with an error that decays geometrically in $n$.

## What remains at each retained scale

The [odd response](../../Lean/FiniteLevel/JetSplitTerms.lean) separates the effect of the complex density on the real reference fields from the effect of the incoming field differences. The final [coefficient formula](../../Lean/FiniteLevel/JetLagLocal.lean) has three parts.

1. **Quadratic phase.** Read the [phase of the incoming density](../../Lean/Observables/ParityFlowRead.lean) relative to its value at zero. At the first step this is the Wilson phase. At later steps it includes the preceding conditional integrations. Its quadratic term has a symmetric matrix $K_i$ common to the three colors. The [contraction](../../Lean/Observables/ParityProfileContract.lean) pairs this matrix with a Gaussian covariance for the real connected field and a third cumulant for the two real marks.
2. **Other density terms.** The [residual](../../Lean/Observables/ParityFlowDensity.lean) includes the quartic phase and terms involving the first grade of the action. These have the same order bound as the matrix contribution.
3. **Incoming fields.** One Gaussian mean probes the connected difference. Two centered pairings probe each individual difference against the opposite real mark. Terms containing both mark differences cost $O(z^2)$ after summation, before division by $d$.

For the matrix term [two-coordinate measurements](../../Lean/Observables/ParityProfileSample.lean) along $(e_p\pm e_q)/2$ at amplitudes $\pm h$ give an entrywise error at most $4h^2$. Let $V$ be the sum of the bounds on the absolute susceptibility masses over all steps. [`Linked.measured_total`](../../Lean/Observables/ParityProfileHistory.lean) uses $h=z^3/(z^3+4V)$ to bound the sum of the absolute errors **after contraction** by $z^3$. The amplitude can decrease with the lattice volume.

For the incoming terms, [`segment_mark` and `segment_bond`](../../Lean/FiniteLevel/JetLagRecent.lean) telescope the last $n$ increments along the stationary lifts. The real source subtractions drop out of the imaginary part. The [prefixes](../../Lean/FiniteLevel/JetLagPrefix.lean) use orders strictly below 34 for the inherited mean, 36 for the newly formed pair and 40 for a single mark. These relatively high orders allow for division by a small number in the [second difference](../../Lean/FiniteLevel/JetRefineProbe.lean)

```math
\frac{f(s)+f(-s)-2f(0)}{2s^2},\qquad s=\beta_i^{-4}.
```

The [Gaussian probes](../../Lean/FiniteLevel/JetRefineMoment.lean) evaluate the fields along clipped high modes. The [upper integral](../../Lean/FiniteLevel/JetRefineUpper.lean) uses integrable majorants so that no measurability assumption on arbitrary chart representatives is needed.

## Two geometric errors

Take $b\le u$ and $b+n\le w$. Let $S_{b,n}$ be the sum of the three contributions above, divided by $d$, over steps $w-b\le i<w+b$. At each of these $2b$ steps the incoming probes involve the $n$ source increments $i-n,\ldots,i-1$. For $Lg/4\le1$ the finite-mesh estimate [`Aligned.lag_error`](../../Lean/Observables/ParityLagScale.lean) is

```math
\begin{aligned}
|W^{\mathrm{full}}_{m,j}-S_{b,n}|
&\le 4C_{\mathrm{split}}(g/4)^2d
 + (C_{\mathrm{rough}}+1+4C_{\mathrm{probe}})(g/4)^3d^2\\
&\quad +(C_{\mathrm{out}}\ell^{-b}+C_{\mathrm{all}}\ell^{-n})(g/4).
\end{aligned}
```

The last two terms control different omissions. Increasing $b$ includes more scales around the separation. Increasing $n$ includes older increments. On a fixed physical path, [`Aligned.independent`](../../Lean/Observables/ParityLagLocal.lean) shows that the result uses expansion choices only in $w-b-n\le i<w+b$, together with the readings and probes on the central scales. **The effective laws and fields themselves may depend on every earlier step.** The dimension of a retained integral can grow with refinement.

Set $n=b$. Given $\varepsilon>0$, [`finite_history`](../../Lean/Observables/ParityLagLimit.lean) allows one to choose $b$ before $L,v,u,w$. For sufficiently small cubes, sufficiently large $v$, all sufficiently large $u$ and then all sufficiently large $w$,

```math
\left|d^5 P_1(d)-S_{b,b}\right|<\varepsilon .
```

The theorem includes existence of the histories and representations. It gives the estimate for every permitted choice. It uses the continuum limit separately at each fixed distance.

## The remaining sign comparison

The [Gaussian reference](PARITY.md#the-remaining-signed-estimate) satisfies $M_{m,j}\le-2\eta_g$ with $\eta_g>0$. Choose $\varepsilon=\eta_g/2$. By [`Grid.fixed_history_test`](../../Lean/Observables/ParityLagSign.lean), it suffices to establish

```math
S_{b,b}\le M_{m,j}+\eta_g
```

on arbitrarily fine grids at one sufficiently short **fixed positive** separation in the family. This would give $d^5P_1(d)<-\eta_g/2$. [The resulting signal](../../Lean/Observables/ParityClover.lean#L154-L161) would distinguish level one from pure Yang–Mills at any choice of the pure theory’s positive coupling and force strictly positive diagonal and shear autocorrelations. The comparison must include the residual density terms and the incoming fields. Bounds on their absolute sizes still allow cancellation of the quadratic phase contribution.

A complementary [subsequence theorem](../../Lean/Observables/ParityProfileTheorem.lean) keeps all preceding increments. It groups the three contributions in pairs of scales at increasing distances from the central pair. Along suitable subsequences the three series converge absolutely and their total equals the corresponding limit of $d^5P_1(d)$. [Negativity of that total](../../Lean/Observables/ParityProfileSignal.lean) is equivalent to some finite subtotal being below the negative of the geometric tail bound. The theorem gives neither a common short-distance limit across subsequences nor a proof of negativity.

## Two checked examples

The first example, `first_sign`, tests the product $A_1$ alone. For an admissible sequence of first steps at fixed $d$, the signal is equivalent to a strictly negative bound on $\mathrm{Im}\,A_1/d$ on arbitrarily fine grids. It uses [the product limit](../../Lean/Observables/ParityFirstLimit.lean) and leaves the coarse integral unevaluated.

The second example, `row_reduction`, gives a way to test a [candidate phase matrix](../../Lean/Observables/ParityProfileCandidate.lean) on just the $2b$ retained scales with $b$ preceding increments each. Suppress the scale index. Let $\widehat K$ be the measured kernel, $K$ the candidate, $\chi$ the Gaussian susceptibility and $W_{ij}$ the exponential row weight. The [row estimate](../../Lean/Observables/ParityProfileStability.lean) uses

```math
\sum_j|\widehat K_{ij}-K_{ij}|W_{ij}\le R_i,\qquad
|\chi_{icj}|\le B_{ic}W_{ij},\qquad B_{ic}\ge0.
```

One may substitute $K$ in the contraction if one adds $\sum_{i,c}B_{ic}R_i$ to the upper bound at this scale. Add the other density terms and the incoming field contributions, then sum and divide by $d$. An upper bound of $M_{m,j}+\eta_g$ on the result implies `lagComparison`. Finding a candidate with sufficiently small total error remains open.

Both examples below were checked separately against the library with `import YMCS`.

```lean
import YMCS

set_option autoImplicit false
open Filter
namespace YMCS.Torus.ParityClover.Grid
open Vacuum.Slice.Continuation
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible.Carry

theorem first_sign {l v : ℕ+} {τ L g m : ℝ} {u : ℕ}
    {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    (hg : 0 < g) (hl : 2 ≤ l.val) (small : L*g/4 ≤ 1) (hm : 0 ≤ m)
    (o : ∀ w, First S r hL g v m u w) :
    Signal hg (geom (separationIndex v l u) hL) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ w in atTop,
        (o w).product.im / distance L (fraction (separationIndex v l u)) ≤ -δ := by
  have t := first_product o hg hl small hm
  unfold continuumOdd at t
  have p := pow_pos (geom (separationIndex v l u) hL).distance_pos 5
  constructor
  · intro h
    have a := mul_neg_of_pos_of_neg p h.negative
    refine ⟨_,half_pos (neg_pos.mpr a),?_⟩
    exact (t.eventually (ge_mem_nhds (by linarith))).frequently
  rintro ⟨δ,hδ,b⟩
  have q := (le_of_tendsto_of_frequently t b).trans_lt (neg_neg_of_pos hδ)
  exact signal_of_negative hg _ (neg_of_mul_neg_right q p.le)

#print axioms first_sign

open Finset
open YMCS.Marked.XJ.Match.Compatible

theorem row_reduction {l v : ℕ+} {τ L g : ℝ} {b u w : ℕ}
    {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L} {P : Cluster.Controls}
    (hl : 2 < l.val) (hg : 0 < g) (hu : b ≤ u) (hw : b ≤ w) (far : b+b ≤ w)
    (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings)
    (c : t.Expansions) (V : t.Views b) (m : A.Candidate t q b)
    (h : (∑ j : Fin (2*b),
      let i := A.index hu hw j
      (Flow.applyMatrix (q i) (m.K i) + m.allowance i + t.residual q i +
        t.shortProbe i (A.within hu hw far j).1 q c V) /
          distance L (fraction (separationIndex v l u))) ≤
        model (separationIndex v l u) g (meshIndex l w) + reserve g) :
    lagComparison S r hL g v P b u w := by
  refine ⟨hu,hw,far,A,t,q,c,V,le_trans (sum_le_sum ?_) h⟩
  intro j _
  let i := A.index hu hw j
  have e : i ∈ A.block b := by
    rw [A.member hl hg]
    have a : i.val = w-b+j.val := rfl
    omega
  have d := Flow.stability (q i) (m.dual i e) (m.row i e) (m.pos i e)
  have y : t.sampledMain q i ≤ Flow.applyMatrix (q i) (m.K i) + m.allowance i :=
    sub_le_iff_le_add'.mp (abs_le.mp d).2
  rw [Aligned.lagCoeff,Linked.limitedAt,dif_pos (A.within hu hw far j).1]
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add y le_rfl) le_rfl)
    (geom _ hL).distance_pos.le

#print axioms row_reduction
end YMCS.Torus.ParityClover.Grid
```
