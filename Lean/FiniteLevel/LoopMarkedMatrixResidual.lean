import LoopMarkedMatrixCompare
/-!
# The full signed angular-origin residual of an incident unitary slot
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
variable {price : Fin n → ℝ}
    (hi : Incident (outSite q₀) hσ (labels M) anchor Z price)

include src row hb W fits mv adm un hn₀ hn hi in
theorem matrix_residual (h : 8*ε ≤ δ) (i : Fin n) :
    let w := outgoing (outSite q₀) hσ (anchor i)
    cost w (cut (angular M n) (touch (labels M i) Z) -
      block M (singleEntry U a c) (fullPair U a c) i) ≤
      2 * (inheritedPrice hσ (inSite q₀) (packed C a c) (labels _) anchor H₁ y s ε δ i +
        w.val (degree M i) * (rootPrice4 hσ (inSite q₀) (packed C a c) (labels _)
          anchor s ε δ i + allowanceTrace s ε δ (C i)) + 64/(3*δ^2) * ε^2 * price i) := by
  intro w
  obtain ⟨u,v,_⟩ := physical_disc src.source
  apply cost_compare w _ _ (enough_variance src h) (covariance_loss (radius_positive src) ε δ u v rfl)
  · have g := hi i (fun _ => True)
    rw [retain_all] at g
    exact (retain_price _ _ _).trans g
  have r := residual src row hb W (represented C a c row.room.le) q₀ hσ anchor H₁ hn i (fun _ => True)
  rw [retain_all] at r
  let Y := block M (single (root L (packed C a c)) s ε δ (point M 1) O)
    (coupling (root L (packed C a c)) s ε δ (point M 1)) i
  let B := block M (singleEntry U a c) (fullPair U a c) i
  let X := cut (angular M n) (touch (labels M i) Z)
  refine (le_of_eq (congrArg (cost w) (sub_add_sub_cancel X Y ((factor (δ/ε)) • B)).symm)).trans
    ((addCost w _ _).trans (add_le_add r ?_))
  unfold Y B
  rw [subtract_scaled _ _ _ _ _ _ _ (matrix_coupling src row hb W C a c U fits q₀ i),atomCost]
  exact mul_le_mul_of_nonneg_left
    (single_correction src row hb W mv C a c U fits q₀ hσ anchor H₁ adm un hn₀ i)
    (SpatialCost.pos _ _)

#print axioms matrix_residual
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
