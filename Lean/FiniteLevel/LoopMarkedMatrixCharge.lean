import LoopMarkedMatrixScale
/-!
# Geometric fourth-order charge at a unitary angular slot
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
variable 
    {σ y : ℝ} (hσ : 0 ≤ σ)
    (anchor : Fin n → Site (fine l M)) {j : ℕ}
    (H₁ : Fin j → Series (Var (fine l M) n)) {Z : Series (Var M n)}
    (hn : Near (outSite (locate ∘ anchor)) (includeLow _ _) hσ (inSite (locate ∘ anchor)) (tagged L (Fin n))
      (packed C a c) (labels _) (labels _) anchor H₁ y s E t b ε δ O Z)
variable (adm : Slice.Admitted G)
    {Z₀ : Series (Var M n)}
    (un : Whole (includeLow _ _) (tagged L (Fin n)) (∑ i, packed C a c i)
      s E t b ε δ G Z₀)
    (hn₀ : Near (outSite (locate ∘ anchor)) (includeLow _ _) hσ (inSite (locate ∘ anchor)) (tagged L (Fin n))
      (packed C a c) (labels _) (labels _) anchor H₁ 0 s E t b ε δ O Z₀)
variable (hi : Incident (outSite (locate ∘ anchor)) hσ (labels M) anchor Z
    (rateBill hσ (inSite (locate ∘ anchor)) (families (packed C a c) H₁ y)
      (labels _) anchor s ε δ))

include src row hb W fits mv adm un hn₀ hn hi in
theorem charged {ρ : ℝ} (hy : 0 ≤ y) (ty : y ≤ 1) (small : y ≤ ρ*ε^2)
    (h : 8*ε ≤ δ) (i : Fin n) :
    cost (outgoing (outSite (locate ∘ anchor)) hσ (anchor i))
      (cut (angular M n) (touch (labels M i) Z) -
        block M (singleEntry U a c) (fullPair U a c) i) ≤
      (fourthScale δ ρ * augmentedPrice hσ (inSite (locate ∘ anchor)) (packed C a c)
        (labels _) anchor H₁ s i + 2*fee s δ * ‖(C i).centerSeries‖) * ε^4 := by
  have p := (physical_disc src.source).2.1
  have x := matrix_residual src row hb W mv C a c U fits (locate ∘ anchor)
    hσ anchor H₁ hn adm un hn₀ hi h i
  dsimp only at x
  rw [at_anchor,one_mul] at x
  have b := fourthBound C a c (locate ∘ anchor) hσ anchor H₁ s ε δ p i
  have k := rateBound C a c (locate ∘ anchor) hσ anchor H₁ s ε δ i hy ty
  have f := extra_fourth hσ (inSite (locate ∘ anchor)) (packed C a c) (labels _)
    anchor H₁ y (s:=s) i small p
  refine x.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add f (add_le_add b le_rfl))
      (mul_le_mul_of_nonneg_left k (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  unfold fourthScale allowanceTrace
  ring

#print axioms charged
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
