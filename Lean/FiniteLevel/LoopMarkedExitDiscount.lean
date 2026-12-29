import LoopMarkedExitScale
/-!
# Matched scalar normalization in the original observable comparison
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

open Combined.Axial
variable (a : ℕ → ℝ)

def matched (step D : ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → Prop
  | _,_,_,_,_,.start _ => True
  | _,_,_,_,_,.next old he sq h move read =>
    matched step D old ∧ CoversRatio C old (Real.exp (D-selfRate C old)) ∧
      selfRate C (Plan.next old he sq h move read) ≤ selfRate C old + step

theorem discounted {step D : ℝ} (ok : C.valid) (paid : matched C step D π₁) :
    Real.exp (selfRate C π₁) * ‖markedInput C β₀ k - reached C π₁‖ ≤
      Real.exp D * accrued step π₁ := by
  induction π₁ with
  | start =>
    change _ * ‖markedInput C β₀ k - markedInput C β₀ k‖ ≤ _ * 0
    simp
  | @next j M β ε A G B E J U W old he sq h move read ih =>
    obtain ⟨v,cover,bill⟩ := paid
    have adm := marked_invariant C old ok
    have r := pass_clip adm move.returns h j
    have y := first_failure (restrictTo W t b).cut h (clip_admitted adm t b j)
      (clip_admitted (invariant old) t b j) cover
    rw [accrued]
    refine (mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub _ (reached C old) _) (Real.exp_pos _).le).trans ?_
    refine switch_scale (ih v) ?_ bill (add_nonneg (norm_nonneg _) (norm_nonneg _))
    change ‖totalIntegral (clip t b j (U (C.mark (Laws.start N β₀ k).a))) -
        totalIntegral (clip t b (j+1) (W.cut.applyK (heat τ ε)
          (U (C.mark (Laws.start N β₀ k).a))))‖ ≤ _
    rw [r]
    exact y

#print axioms matched
#print axioms discounted
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

