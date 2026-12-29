import LoopMarkedMatrixCharge
/-!
# One true conditional logarithm with the incident unitary fourth-order residual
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
    (H₁ : Fin j → Series (Var (fine l M) n))
    (adm : Slice.Admitted G)
    (step : PairedStep s E t b ε δ G L O)
    (q₁ : Fin j → Site (fine l M))
def Charge (s : Scale l m H) (ε δ ρ : ℝ) (U : Fin n → Model l M ε δ)
    (Z : Series (Var M n)) : Prop :=
  ∀ i, cost (outgoing (outSite (locate ∘ anchor)) hσ (anchor i))
      (cut (angular M n) (touch (labels M i) Z) -
        block M (singleEntry U a c) (fullPair U a c) i) ≤
      (fourthScale δ ρ * augmentedPrice hσ (inSite (locate ∘ anchor)) (packed C a c)
        (labels _) anchor H₁ s i + 2*fee s δ * ‖(C i).centerSeries‖) * ε^4

include src row hb W fits mv adm step q₁ in
theorem measured_charge [NeZero n]
    (rt : σ ≤ rateOut s) {ρ : ℝ} (hy : 0 ≤ y) (ty : y ≤ 1)
    (small : y ≤ ρ*ε^2) (h : 8*ε ≤ δ)
    (loc : ∀ x, demand hσ (inSite (locate ∘ anchor)) (packed C a c) anchor x +
      demand hσ (inSite (locate ∘ anchor)) H₁ q₁ x ≤ quota s/4)
    (pay : ∀ i, 2 * augmentedPrice hσ (inSite (locate ∘ anchor)) (packed C a c)
      (labels _) anchor H₁ s i ≤ 1)
    (off : cut (unionAt (labels _) univ) (∑ i, H₁ i) = 0) :
    ∃ Z, Whole (includeLow _ _) (tagged L (Fin n))
      ((∑ i, packed C a c i) + y • ∑ i, H₁ i) s E t b ε δ G Z ∧
      Incident (outSite (locate ∘ anchor)) hσ (labels M) anchor Z
        (rateBill hσ (inSite (locate ∘ anchor)) (families (packed C a c) H₁ y)
          (labels _) anchor s ε δ) ∧
      Charge C a c hσ anchor H₁ s ε δ ρ U Z ∧
      Pairs (outSite (locate ∘ anchor)) hσ (inSite (locate ∘ anchor))
        (families (packed C a c) H₁ y) (labels _) (labels _) anchor s ε δ Z := by
  have go (z : ℝ) (hz : 0 ≤ z) (kz : z ≤ 1) :=
    step (packed C a c) anchor H₁ q₁ (fun i : Fin n => {i}) (locate ∘ anchor) anchor
      z hσ rt loc hz kz pay (pack_all _ _ _) off
  obtain ⟨Z₀,u,_,k,_⟩ := go 0 le_rfl zero_le_one
  rw [zero_smul,add_zero] at u
  obtain ⟨Z,v,p,g,f⟩ := go y hy ty
  exact ⟨Z,v,p,charged src row hb W mv C a c U fits hσ anchor H₁ g adm u k p hy ty small h,f⟩

#print axioms measured_charge
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
