import LoopMarkedMatrixResidual
import LoopMarkedWithPrice
/-!
# Absorbing the variance correction with the fourth-order angular price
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
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
variable (C : Fin n → Chart (fine l M) t b) (a c : Fin n → Color)
    (q₀ : Fin n → Point (fine l M) 1)
    {σ y : ℝ} (hσ : 0 ≤ σ) (anchor : Fin n → Site (fine l M)) {j : ℕ}
    (H₁ : Fin j → Series (Var (fine l M) n))

lemma at_anchor (i : Fin n) :
    (outgoing (outSite (locate ∘ anchor)) hσ (anchor i)).val (degree M i) = 1 := by
  simp [outgoing,Marked.anchor,SpatialCost.actual,SpatialCost.positions,degree,
    TwoFields.whereAt,outSite,scaledSite]

lemma rateBound (s : Scale l m H) (ε δ : ℝ) (i : Fin n) (hy : 0 ≤ y) (ty : y ≤ 1) :
    rateBill hσ (inSite q₀) (families (packed C a c) H₁ y) (labels _) anchor s ε δ i ≤
      augmentedPrice hσ (inSite q₀) (packed C a c) (labels _) anchor H₁ s i *
        (1048576/δ)^2 * ε^2 := by
  unfold rateBill augmentedPrice
  rw [rootInput,families_sum,touch_linear]
  refine le_trans (mul_le_mul_of_nonneg_right
    ((allowance_add _ _ _ _ _ hy).trans (add_le_add le_rfl
      (mul_le_of_le_one_left (allowance_nn _ _ _ _) ty))) (sq_nonneg _)) ?_
  unfold rootInput
  exact le_of_eq (by ring)

lemma fourthBound (s : Scale l m H) (ε δ : ℝ) (hδ : 0 < δ) (i : Fin n) :
    rootPrice4 hσ (inSite q₀) (packed C a c) (labels _) anchor s ε δ i ≤
      augmentedPrice hσ (inSite q₀) (packed C a c) (labels _) anchor H₁ s i *
        High.expense δ 4 * ε^4 := by
  rw [rootPrice4,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (allowance_nn _ _ _ _))
    (mul_nonneg (expense_nn hδ _) (by positivity))

def fourthScale (δ ρ : ℝ) :=
  2 * (2 * High.expense δ 4 + (2*ρ + 64/(3*δ^2)) * (1048576/δ)^2)

lemma fourthScale_nn (hδ : 0 < δ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ fourthScale δ ρ := by
  have p := expense_nn hδ 4
  unfold fourthScale
  positivity

#print axioms at_anchor
#print axioms rateBound
#print axioms fourthBound
#print axioms fourthScale_nn
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
