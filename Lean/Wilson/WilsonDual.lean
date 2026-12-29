import WilsonCalmTarget
/-!
# First rejection for two traces using the sum of their own charges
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


variable {o : ℕ} (D : Panel.Family N o)

def jointRate := selfRate C π₁ + selfRate D π₁

lemma joint_factor :
    (Real.exp (jointRate C π₁ D) : ℂ) =
      (Real.exp (selfRate C π₁) : ℂ) * (Real.exp (selfRate D π₁) : ℂ) := by
  rw [jointRate,Real.exp_add,Complex.ofReal_mul]

def BothMatched (step Y₀ : ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → Prop
  | _,_,_,_,_,.start _ => True
  | _,_,_,_,_,.next old he sq h move read =>
    BothMatched step Y₀ old ∧ CoversRatio (C.combine D) old (Real.exp (Y₀-jointRate C old D)) ∧
      jointRate C (Plan.next old he sq h move read) D ≤ jointRate C old D + step

open Combined.Axial in
theorem discount_pair {step Y₀ : ℝ} (ok : (C.combine D).valid) (paid : BothMatched C D step Y₀ π₁) :
    Real.exp (jointRate C π₁ D) * ‖markedInput (C.combine D) β₀ k - reached (C.combine D) π₁‖ ≤
      Real.exp Y₀ * accrued step π₁ := by
  induction π₁ with
  | start =>
    change _ * ‖markedInput (C.combine D) β₀ k - markedInput (C.combine D) β₀ k‖ ≤ _ * 0
    simp
  | @next j M β ε A G B E J U W old he sq h move read ih =>
    obtain ⟨v,cover,bill⟩ := paid
    have adm := marked_invariant (C.combine D) old ok
    have r := pass_clip adm move.returns h j
    have y := first_failure (restrictTo W t b).cut h (clip_admitted adm t b j)
      (clip_admitted (invariant old) t b j) cover
    rw [accrued]
    refine (mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub _ (reached (C.combine D) old) _) (Real.exp_pos _).le).trans ?_
    refine switch_scale (ih v) ?_ bill (add_nonneg (norm_nonneg _) (norm_nonneg _))
    change ‖totalIntegral (clip t b j (U ((C.combine D).mark (Laws.start N β₀ k).a))) -
        totalIntegral (clip t b (j+1) (W.cut.applyK (heat τ ε)
          (U ((C.combine D).mark (Laws.start N β₀ k).a))))‖ ≤ _
    rw [r]
    exact y


#print axioms joint_factor
#print axioms BothMatched
#print axioms discount_pair
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
