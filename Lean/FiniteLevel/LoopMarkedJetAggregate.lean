import LoopMarkedJetKey
/-!
# Aggregate signed coefficient error at an incoming layer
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
variable {F : Fin n → Series (Var (fine l M) n)}
    {ψ : Fin n → Field (fine l M) → ℂ} (rep : Represents t b F ψ)
    {α : Fin n → ℂ} (ha : disk α)
variable (q₀ : Fin n → Point (fine l M) 1)
    {σ y : ℝ} (hσ : 0 ≤ σ)
    (anchor : Fin n → Site (fine l M)) {j : ℕ}
    (H₁ : Fin j → Series (Var (fine l M) n)) {Z : Series (Var M n)}
    (hn : Near (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L (Fin n))
      F (labels _) (labels _) anchor H₁ y s E t b ε δ O Z)
lemma projected (N : Shape) (i : Fin n) (w : Weight (Var N n →₀ ℕ))
    (Y : Series (Var N n)) (f : Option (Fin n) → ℂ)
    (h : ∀ a, entry (key N i a) Y = f a) :
    ∑ a, w.val (key N i a) * ‖f a‖ ≤ cost w Y := by
  have k := (SpatialCost.converges w Y).sum_le_tsum (univ.image (key N i))
    (fun m _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))
  rw [sum_image (key_injective N i).injOn] at k
  simp only [h] at k
  exact k

lemma absolute_row (N : Shape) (i : Fin n) (w : Weight (Var N n →₀ ℕ))
    (Z : Series (Var N n)) (r : ℝ)
    (h : ∀ P, cost w (touch (labels N i) (retain P Z)) ≤ r) :
    ∑ a, w.val (key N i a) * ‖entry (key N i a) Z‖ ≤ r := by
  apply le_trans _ (h (fun _ => True))
  apply projected
  intro a
  rw [touch_entry,if_neg (keeps N i a),retain_entry,if_pos trivial]

lemma absolute_error (N : Shape) (c : Fin n → ℂ) (q : Fin n → Fin n → ℂ)
    (i : Fin n) (w : Weight (Var N n →₀ ℕ))
    (Z : Series (Var N n)) (r : ℝ)
    (h : ∀ P, cost w (retain P
      (cut (angular N n) (touch (labels N i) Z) - block N c q i)) ≤ r) :
    ∑ a, w.val (key N i a) * ‖entry (key N i a) Z - predicted c q i a‖ ≤ r := by
  apply le_trans _ (h (fun _ => True))
  apply projected
  intro a
  have f (m : Var N n →₀ ℕ) (U V : Series (Var N n)) :
      entry m (U - V) = entry m U - entry m V := map_sub (projection m) U V
  rw [retain_entry,if_pos trivial,f,projection_key,block_entry]

include src row W hb rep hn in
theorem aggregate (i : Fin n) :
    ∑ a, (outgoing (outSite q₀) hσ (anchor i)).val (key M i a) *
      ‖entry (key M i a) Z - predicted (single (root L F) s ε δ (point M 1) O)
        (coupling (root L F) s ε δ (point M 1)) i a‖ ≤
      inheritedPrice hσ (inSite q₀) F (labels _) anchor H₁ y s ε δ i :=
  absolute_error _ _ _ _ _ _ _ (residual src row hb W rep q₀ hσ anchor H₁ hn i)

#print axioms projected
#print axioms absolute_row
#print axioms absolute_error
#print axioms aggregate
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
