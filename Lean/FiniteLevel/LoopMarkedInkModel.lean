import LoopMarkedInkTransit
/-!
# One actual common tangent per matrix even with four independent tags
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


namespace Ink
variable {n₀ : ℕ} (e : Fin n ≃ Fin n₀ × Color × Color)
    (V : Fin n₀ → Chart (fine l M) t b)
    {G₁ : Field (fine l M) → ℂ} {T K : Series (Var (fine l M) n)}
    (cv : MatrixPrice l hσ q (tagsOf e V) w₁)

theorem oneModel {U : Fin n → Model l M ε δ}
    (p : 0 < ε) (g : 0 < δ) (fits : ∀ i, Chart.Fits W (V (slot e i)) (U i)) :
    ∃ L : Fin n₀ → Model l M ε δ, (∀ i, Chart.Fits W (V i) (L i)) ∧
      (∀ i, (U i).p = (L (slot e i)).p) ∧
      (∀ i, perSlot U (left e) (right e) i =
        perSlot (L ∘ slot e) (left e) (right e) i) := by
  let L := fun i => U (e.symm (i,0,0))
  have q (i) : Chart.Fits W (V i) (L i) := by
    simpa only [slot,Equiv.apply_symm_apply] using fits (e.symm (i,0,0))
  have a (i) : (U i).p = (L (slot e i)).p :=
    Model.unique _ _ p (div_pos g p)
      (fun X h => (fits i X h).trans ((q _ X h).symm))
  have b : singleEntry U (left e) (right e) = singleEntry (L ∘ slot e) (left e) (right e) := by
    funext i
    simp only [singleEntry,Model.fullLead,Function.comp_apply,a]
  have c : fullPair U (left e) (right e) = fullPair (L ∘ slot e) (left e) (right e) := by
    funext i j
    simp only [fullPair,Function.comp_apply,a]
  exact ⟨L,q,a,fun i => by rw [perSlot,perSlot,b,c]⟩

#print axioms oneModel
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
