import LoopMarkedMatrixCasimir
/-!
# Simultaneous estimate for the scalar and Casimir parts of the signed slot row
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
variable {s₀ : Scale l m H}
  {R K : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable (C : Fin n → Chart (fine l M) t b)
    (a c : Fin n → Color) (U : Fin n → Model l M ε δ)
    (fits : ∀ i, Chart.Fits W (C i) (U i))
variable (q₀ : Fin n → Point (fine l M) 1)
    {σ y : ℝ} (hσ : 0 ≤ σ)
    (anchor : Fin n → Site (fine l M)) {j : ℕ}
    (H₁ : Fin j → Series (Var (fine l M) n)) {Z : Series (Var M n)}
    (hn : Near (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L (Fin n))
      (packed C a c) (labels _) (labels _) anchor H₁ y s E t b ε δ O Z)
variable (adm : Slice.Admitted G)
    {Z₀ : Series (Var M n)}
    (un : Whole (includeLow _ _) (tagged L (Fin n)) (∑ i, packed C a c i)
      s E t b ε δ G Z₀)
    (hn₀ : Near (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L (Fin n))
      (packed C a c) (labels _) (labels _) anchor H₁ 0 s E t b ε δ O Z₀)
def singleEntry (U : Fin n → Model l M ε δ) (a c : Fin n → Color) (i : Fin n) :=
  (U i).fullLead (a i) (c i)

def allowanceTrace (s : Scale l m H) (ε δ : ℝ) (C : Chart (fine l M) t b) :=
  fee s δ * ‖C.centerSeries‖ * ε^4

include src row hb W fits q₀ mv adm un hn₀ in
theorem single_correction (i : Fin n) :
    ‖single (root L (packed C a c)) s ε δ (point M 1) O i -
      (factor (δ/ε):ℂ) * singleEntry U a c i‖ ≤
      rootPrice4 hσ (inSite q₀) (packed C a c) (labels _) anchor s ε δ i +
      allowanceTrace s ε δ (C i) := by
  have v := root_error src row hb W (represented C a c row.room.le) q₀ hσ anchor H₁ hn₀ i
  simp only [inheritedPrice,mul_zero,zero_mul,add_zero] at v
  have h := matrix_error src row hb W q₀ mv C a c U fits un adm i
  exact (norm_sub_le_norm_sub_add_norm_sub _ (entry (degree M i) Z₀) _).trans
    (add_le_add ((norm_sub_rev _ _).trans_le v) h)

include src row hb W fits q₀ mv adm un hn₀ hn in
theorem combined_clipped (i : Fin n) :
    let w := outgoing (outSite q₀) hσ (anchor i)
    let P := predicted (singleEntry U a c) (fullPair U a c) i
    ∑ k, w.val (key M i k) * ‖entry (key M i k) Z - (factor (δ/ε):ℂ) * P k‖ ≤
      inheritedPrice hσ (inSite q₀) (packed C a c) (labels _) anchor H₁ y s ε δ i +
      w.val (degree M i) * (rootPrice4 hσ (inSite q₀) (packed C a c) (labels _) anchor s ε δ i +
      allowanceTrace s ε δ (C i)) := by
  intro w P
  let A := predicted (single (root L (packed C a c)) s ε δ (point M 1) O)
      (coupling (root L (packed C a c)) s ε δ (point M 1)) i
  have g := aggregate src row hb W (represented C a c row.room.le) q₀ hσ anchor H₁ hn i
  have k := single_correction src row hb W mv C a c U fits q₀ hσ anchor H₁ adm un hn₀ i
  have h : ∀ j, A (some j) = (factor (δ/ε):ℂ) * P (some j) := by
    intro j
    unfold A P
    simp only [predicted]
    split
    · rw [matrix_coupling src row hb W C a c U fits q₀,mul_div_assoc]
    rw [matrix_coupling src row hb W C a c U fits q₀]
  let u : Option (Fin n) → ℝ := fun j =>
    w.val (key M i j) * ‖A j - (factor (δ/ε):ℂ) * P j‖
  refine le_trans ?_ (add_le_add g (show ∑ j, u j ≤ _ from ?_))
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    unfold u
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (SpatialCost.pos _ _)
  rw [sum_eq_single none]
  · exact mul_le_mul_of_nonneg_left k (SpatialCost.pos _ _)
  · rintro (_|j) _ ne
    · exact (ne rfl).elim
    simp [u,h]
  simp

#print axioms single_correction
#print axioms combined_clipped
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
