import LoopMarkedPanelTransit
/-!
# A single physical tangent and weighted central bill per step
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
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
variable {s₀ : Scale l m H}
    {R₀ K₀ : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Vacuum.Branch l M β τ A₀}
    {W₀ : Comparison.Window l M} (mv : Move s₀ s R₀ K₀ t b ε δ E₀ E W₀)
    (stage : Stage M (fine l M) t b D)
    (adm : Slice.Admitted G) (step : PairedStep s E t b ε δ G L O)
    {C : Fin n → Chart (fine l M) t b} (coh : ∀ i, (C i).Rotates)
    (z : SingleChart t) (ht : 0 < t)
    {σ y ρ w₁ : ℝ} {hσ : 0 ≤ σ} {q : Fin n → Site (fine l M)}
variable {ub : Fin n → Axis} {B : ℝ} (htau : 0 ≤ heat τ ε)
    (env : Envelope s σ B w₁) (multi : Multiplicity q ub B)
    (active : gain s δ * ε^2 ≤ 1) (cap : 8*ε ≤ δ)
    (cm : MatrixPrice l hσ q C w₁)
    (d : Quarter hσ D)
    (cert : CertifiedPair s E t b ε δ ξ G D (Hue.gaugeCopy P))


namespace Panel
open Ink (slot)
variable {n₀ : ℕ} {d₀ : ℕ+} (e : Fin n ≃ Fin (4*n₀) × Fin d₀.val) (p : Rule n₀)
    (V : Fin n₀ → Chart (fine l M) t b)
    {G₁ : Field (fine l M) → ℂ} {T K : Series (Var (fine l M) n)}
    (cv : MatrixPrice l hσ q (sheets e V) w₁)


theorem oneModel {U : Fin n → Model l M ε δ}
    (p : 0 < ε) (g : 0 < δ) (fits : ∀ i, Chart.Fits W (V (slot (labels e) i)) (U i)) :
    ∃ L : Fin n₀ → Model l M ε δ, (∀ i, Chart.Fits W (V i) (L i)) ∧
      (∀ i, (U i).p = (L (slot (labels e) i)).p) ∧
      (∀ r Y, Calculated q (Ink.left (labels e)) (Ink.right (labels e)) U Y hσ r →
        Calculated q (Ink.left (labels e)) (Ink.right (labels e)) (L ∘ slot (labels e)) Y hσ r) ∧
      (∀ i, perSlot U (Ink.left (labels e)) (Ink.right (labels e)) i =
        perSlot (L ∘ slot (labels e)) (Ink.left (labels e)) (Ink.right (labels e)) i) := by
  let L := fun i => U (index e i)
  have qt (i) : Chart.Fits W (V i) (L i) := by
    simpa only [index_slot] using fits (index e i)
  have a (i) : (U i).p = (L (slot (labels e) i)).p :=
    Model.unique _ _ p (div_pos g p)
      (fun X h => (fits i X h).trans ((qt _ X h).symm))
  have b : singleEntry U (Ink.left (labels e)) (Ink.right (labels e)) = singleEntry (L ∘ slot (labels e)) (Ink.left (labels e)) (Ink.right (labels e)) := by
    funext i
    simp only [singleEntry,Model.fullLead,Function.comp_apply,a]
  have c : fullPair U (Ink.left (labels e)) (Ink.right (labels e)) = fullPair (L ∘ slot (labels e)) (Ink.left (labels e)) (Ink.right (labels e)) := by
    funext i j
    simp only [fullPair,Function.comp_apply,a]
  exact ⟨L,qt,a,(by unfold Calculated; rw [b,c]; tauto),fun i => by rw [perSlot,perSlot,b,c]⟩

#print axioms oneModel
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

