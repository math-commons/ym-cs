import LoopMarkedTransit
/-!
# Recover the weighted stationary bounds at any prescribed certified representative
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
open ScoreRows.Propagation ScoreRows.Propagation.Assembly
open YMCS.Descent YMCS.Descent.Stokes YMCS.Descent.First
open Smoothing Smoothing.MatrixData
open YMCS.SeriesGradient
variable {D' : AnglesAt l M} {S : EdgeRows l M}
    {μ c Z a r₀ t₀ σ : ℝ} {χ : Schur.Cov (fine l M)}

lemma unique_rows (h : Descent.Chart.Follows E P c D) (g : Descent.Chart.Follows E P c D') :
    D = D' := by
  funext j
  apply YMCS.Degrees.germ_ext
  filter_upwards [h,g] with u hu gu k
  rw [← eval_eq _ _ k,← eval_eq _ _ k,hu j,gu j]

theorem quarter_at
    (w : StageRoom l τ c μ a r₀ t₀)
    (st : Assembly.Inputs.Stage l τ n (fine l M) β χ A)
    (h : Descent.Chart.Follows E P (t/2) D)
    (r : Representative E P S μ c) (ht : 0 < t) (top : t ≤ t₀)
    (hσ : 0 ≤ σ) (rt : σ ≤ r₀) : Quarter hσ D := by
  obtain ⟨D',g,_,p⟩ := w.reads σ t rt ht top hσ st E P S r
  rw [unique_rows h g]
  exact p

#print axioms unique_rows
#print axioms quarter_at
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

