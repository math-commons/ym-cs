import LoopMarkedMatrixUnique
/-!
# The actual charged expansion with one choice of tangents for every admissible set of entries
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
    (adm : Slice.Admitted G)
    (step : PairedStep s E t b ε δ G L O)
include src row hb W mv adm step in
theorem observed_charge [NeZero n] (coherent : ∀ i, (C i).Rotates) :
    ∃ U : Fin n → Model l M ε δ, (∀ i, Chart.Fits W (C i) (U i)) ∧
    ∀ (a c : Fin n → Color) {σ y : ℝ} (hσ : 0 ≤ σ)
      (anchor : Fin n → Site (fine l M)) {j : ℕ}
      (H₁ : Fin j → Series (Var (fine l M) n)) (q₁ : Fin j → Site (fine l M)),
    σ ≤ rateOut s → ∀ {ρ : ℝ}, 0 ≤ y → y ≤ 1 →
    y ≤ ρ*ε^2 → 8*ε ≤ δ →
    (∀ x, demand hσ (inSite (locate ∘ anchor)) (packed C a c) anchor x +
      demand hσ (inSite (locate ∘ anchor)) H₁ q₁ x ≤ quota s/4) →
    (∀ i, 2 * augmentedPrice hσ (inSite (locate ∘ anchor)) (packed C a c)
      (labels _) anchor H₁ s i ≤ 1) →
    cut (unionAt (labels _) univ) (∑ i, H₁ i) = 0 →
    ∃ Z, Whole (includeLow _ _) (tagged L (Fin n))
      ((∑ i, packed C a c i) + y • ∑ i, H₁ i) s E t b ε δ G Z ∧
      Incident (outSite (locate ∘ anchor)) hσ (labels M) anchor Z
        (rateBill hσ (inSite (locate ∘ anchor)) (families (packed C a c) H₁ y)
          (labels _) anchor s ε δ) ∧
      Charge C a c hσ anchor H₁ s ε δ ρ U Z ∧
      Pairs (outSite (locate ∘ anchor)) hσ (inSite (locate ∘ anchor))
        (families (packed C a c) H₁ y) (labels _) (labels _) anchor s ε δ Z := by
  choose U fits using fun i => (C i).probe_exists src row hb W mv (coherent i)
  refine ⟨U,fits,?_⟩
  intro a c σ y hσ anchor j H₁ q₁ rt ρ hy ty small h loc pay off
  exact measured_charge src row hb W mv C a c U fits hσ anchor H₁ adm step q₁
    rt hy ty small h loc pay off

#print axioms observed_charge
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
