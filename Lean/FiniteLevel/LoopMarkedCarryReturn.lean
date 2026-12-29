import LoopMarkedRounding
/-!
# Explicit inherited price in the next scale's original variables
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
variable {σ : ℝ} (hσ : 0 ≤ σ)
    (q : Fin n → Site (fine l M))
    (o : Site (fine l M))
    (hl : 2 ≤ l.val) (slow : 24*σ ≤ l.val)
include hl slow in
lemma round_point (i : Fin n) (m : Var M n →₀ ℕ) :
    (indexed l hσ (parents q) i).val m ≤
      2 * (w (target q) hσ {scaledSite l (q i)}).val m := by
  let r := 2*σ*(1/(l.val:ℝ))
  have a : r ≤ σ := by
    have g : (2:ℝ) ≤ l.val := by exact_mod_cast hl
    unfold r
    rw [one_div,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right g hσ]
  have b : r * 6 ≤ 1/2 := by
    unfold r
    rw [one_div,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [slow]
  have k : Real.exp (r*6) ≤ 2 :=
    (Real.exp_le_exp.mpr b).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).trans (by norm_num))
  let d := Metric.diam (areaOf (scaledSite l (q i)) (target q) m)
  have j : Real.exp (r*(d+6)) ≤ 2 * Real.exp (σ*d) := by
    rw [mul_add,add_comm,Real.exp_add]
    exact mul_le_mul k (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right a
      Metric.diam_nonneg)) (Real.exp_pos _).le zero_le_two
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (diam_round q i m)
    (angleRate l hσ))).trans j

include hl slow in
theorem round_cost (i : Fin n) (Z : Series (Var M n)) :
    cost (indexed l hσ (parents q) i) Z ≤ 2 * cost (leaves hσ q i) Z := by
  rw [leaves_w,cost,cost,← tsum_mul_left]
  apply (SpatialCost.converges _ _).tsum_le_tsum _
    ((SpatialCost.converges _ _).mul_left 2)
  intro m
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (round_point hσ q hl slow i m) (norm_nonneg _)

include hl slow in
theorem carry_return (h : Quarter hσ D)
    {R : Series (Var (fine l M) n)} {Z : Series (Var M n)}
    (inc : Inherited R) {f : Fin n → ℝ}
    (bill : Incident (outSite (locate ∘ q)) hσ (labels M) q Z f) (i : Fin n) :
    cost (indexed l hσ (parents q) i) (touch (labels M i) (carry D R Z)) ≤
      cost (indexed l hσ q i) (touch (labels _ i) R) / 2 + 2 * f i := by
  refine (round_cost hσ q hl slow i _).trans ((mul_le_mul_of_nonneg_left
    (carry_cost hσ q h inc bill i) zero_le_two).trans ?_)
  change 2 * (cost (indexed l hσ q i) (touch (labels _ i) R) * (1/4) + f i) ≤ _
  exact le_of_eq (by ring)

#print axioms round_point
#print axioms round_cost
#print axioms carry_return
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

