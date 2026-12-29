import LoopMarkedExitFunds
/-!
# The uncut observable is controlled by a weighted sum over actual unmarked failures
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

variable {μ κ : ℝ} {ub : Fin n → Axis}
    (a : Ready s δ β) (g : 0 ≤ w₁)
    (po : 0 < b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (arc : Reach C w σ μ κ) (all : ∀ j k, (w j k).claimed)
    (ok : C.valid) {I : ℕ}

    (pool : ∀ γ : ℝ, β ≤ γ → ∀ j : ℕ, I ≤ j →
      Room s δ w₁ γ d μ (offset κ μ σ) B₀ j)

lemma charged_unrestricted {D step Z₀ : ℝ} (ok : C.valid)
    (paid : matched C step D π₁) (p : 0 < i)
    (same : YMCS.Torus.Z N β₀ k = (Z₀:ℂ)) (pos : 0 < Z₀) :
    ‖(Real.exp (selfRate C π₁) : ℂ) * YMCS.Torus.expectation β₀ k C.fn -
      rescaled C π₁ (Real.exp (selfRate C π₁)) Z₀‖ ≤
    Real.exp D * accrued step π₁ / Z₀ := by
  have t : YMCS.Torus.expectation β₀ k C.fn =
      markedInput C β₀ k / YMCS.Torus.Z N β₀ k := rfl
  rw [t,same,rescaled,chart_total C π₁ p,← mul_div_assoc,← sub_div,← mul_sub,norm_div,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  exact div_le_div_of_nonneg_right (discounted C π₁ ok paid) pos.le

include a g po hb mu lrg multi b₀ arc all ok pool in
theorem compare_uncut {Z₀ : ℝ} (time : 1 ≤ β) (give : Supplied C e w₁ π₁)
    (p : 0 < i) (same : YMCS.Torus.Z N β₀ k = (Z₀:ℂ)) (pos : 0 < Z₀) :
    ‖(Real.exp (selfRate C π₁) : ℂ) * YMCS.Torus.expectation β₀ k C.fn -
      rescaled C π₁ (Real.exp (selfRate C π₁)) Z₀‖ ≤
    Real.exp (uniformBill n s δ w₁ β₀ d μ κ B₀ σ I) *
      accrued (feePerLayer s δ β₀ w₁ n) π₁ / Z₀ :=
  charged_unrestricted C π₁ ok
    (matching C π₁ e a g po hb w mu lrg multi b₀ arc all ok pool time give).1
    p same pos

#print axioms charged_unrestricted
#print axioms compare_uncut
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

