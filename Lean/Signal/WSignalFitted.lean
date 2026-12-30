import WSignalHigh
/-!
# A fitted physical slot has exactly the model jet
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
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Signal
open Slot YMCS.Curvature.Block
open YMCS.Ward.Path YMCS.HighForm.Series
open Combined.Axial
open scoped RealInnerProductSpace ContDiff
open ScoreRows Propagation.Assembly
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A P : Field (fine l M) → ℝ}
variable {B : Branch l M β τ A} {E : Branch l M β τ P}
variable {t c ε δ m H R K : ℝ} {U : Comparison.Window l M} {s₁ s₂ : Scale l m H}
    (motion : Move s₁ s₂ R K t c ε δ B E U)

lemma fitted {Z₀ : CoreForm E t 0} {V : Chart (fine l M) t c} {L : Model l M ε δ}
    (ok : Chart.Fits Z₀ V L) (p : 0 < ε) (d : 0 < δ) (X : Modes l M) :
    Jet (fun s : ℝ => (V.value (displaced Z₀ ε (s • X))).val) (Colour.lie (ε • L.p X)) := by
  have a := L.linear.jet X
  have h : 0 < δ/ε := div_pos d p
  have g : Continuous (fun z : ℝ => z • X) := by fun_prop
  have t := g.tendsto 0
  rw [zero_smul] at t
  have e : ∀ᶠ z : ℝ in 𝓝 0, V.value (displaced Z₀ ε (z • X)) = L.U (z • X) := by
    filter_upwards [t.eventually (Metric.closedBall_mem_nhds 0 h)] with z hz
    apply (ok _ _).symm
    rw [box_balls]
    exact fun i => (norm_le_pi_norm _ i).trans (by simpa using hz)
  refine ⟨?_,fun i k => (a.2 i k).congr_of_eventuallyEq ?_⟩
  · simpa only [e.self_of_nhds] using a.1
  filter_upwards [e] with s g using by rw [g]

#print axioms fitted
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
