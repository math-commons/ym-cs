import LoopMarkedPanelPlan
/-!
# A retained signed integral, inherited ledger and both weighted charges at each scale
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


namespace Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

def path (w₁ : ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U →
      (Fin n → Chart M t b) → Series (Var M r) → Series (Var M r) →
      (Fin r → Series (Fin r)) → Prop
  | _,_,_,_,_, .start _,V,T,K₁,X => V = C.linear t b ∧ T = 0 ∧ K₁ = 0 ∧ X = 0
  | _,_,_,_,_, .next (M := M) (i := i) (E := E) (ε := ε) (J := J₀) (U := U₀)
      old _ _ _ _ read,V,T,K₁,X =>
    ∃ (V₀ : Fin n → Chart (fine l M) t b) (T₀ K₀ : Series (Var (fine l M) r))
      (X₀ : Fin r → Series (Fin r)),
      path w₁ old V₀ T₀ K₀ X₀ ∧
      MatrixPrice l hσ (sites C old) V₀ (reduced l w₁ i) ∧
      Ledger e C.rule l hσ (sites C old ∘ slot (labels e)) (fixed s δ β₀ w₁)
        V₀ J₀ (U₀ (C.mark (Laws.start N β₀ k).a)) T₀ K₀ ∧
      ∃ (stage : Stage M (fine l M) t b read.D) (W : CoreForm E t 0)
        (L : Fin n → Model l M ε δ) (Y : Series (Var M r)),
        stage.field = stationField E read.P t ∧
        (∀ j, Chart.Fits W (V₀ j) (L j)) ∧
        ev 0 Y = 0 ∧
        Signed s E t b ε δ ξ J₀ read.D read.P
          (bundle (sheets e V₀) (Ink.left (labels e)) (Ink.right (labels e)) T₀ K₀)
          (bundle (sheets e V) (Ink.left (labels e)) (Ink.right (labels e)) T K₁) ∧
        (∀ j, cost (leaves hσ (sites C old ∘ slot (labels e)) j) (touch (Slot.labels M j) Y)
          ≤ price2 s δ * ε^2 * reduced l w₁ i) ∧
        Calculated (sites C old ∘ slot (labels e)) (Ink.left (labels e)) (Ink.right (labels e))
          (L ∘ slot (labels e)) Y hσ (price4 s δ (gain s δ) * ε^4 * reduced l w₁ i) ∧
        V = stage.pull ∘ V₀ ∧ T = carry read.D T₀ Y ∧ K₁ = credit read.D K₀ Y ∧
        X = (fun j => X₀ j +
          perSlot (L ∘ slot (labels e)) (Ink.left (labels e)) (Ink.right (labels e)) j)

def history (w₁ : ℝ) (V : Fin n → Chart M t b) (T K₁ : Series (Var M r))
    (X : Fin r → Series (Fin r)) : Prop :=
  (∀ j, (V j).value = (C.linear t b j).value ∘ π₁.back) ∧
  path C e w₁ π₁ V T K₁ X ∧
  Ledger e C.rule l hσ (sites C π₁ ∘ slot (labels e)) (fixed s δ β₀ w₁) V
    J (U (C.mark (Laws.start N β₀ k).a)) T K₁ ∧
  (∀ j, ‖incident K₁ j - X j‖ ≤ totalBill s δ β₀ w₁ β) ∧
  (0 < i → ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → J (expPoint t v) ≠ 0)

#print axioms path
#print axioms history
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

