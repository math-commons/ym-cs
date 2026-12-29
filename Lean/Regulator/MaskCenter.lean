import MaskSetup
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

/-- The removed real scalar is bounded in units of the original trace at
fixed stopping mesh. No lower bound on the retained pointwise phase is
needed away from the identity. -/
lemma center_upper {W : Laws N} {I J : Laws M} {x y : ℝ}
    (q : 0 < ‖W.trace‖) (w : W.positive) (g : W.good)
    (h : Forest.BallPair J F C b ρ) (a : Forest.Prices b D)
    (b₀ : 1 ≤ F) (o : 0 ≤ ρ) (v : Run W I J)
    (s : Comparison.Saved W J d) (u : exp (-d) ≤ 1/2)
    (live : J.live 1) (e : J.loss 1 = x) (w₀ : discrepancy W x ≤ y) :
    ‖J.a 1‖/‖W.trace‖ ≤ exp (y - Forest.floorLog M C 0 D (√F)) := by
  obtain ⟨f,t⟩ := h.calibrate a b₀ o v g w s u
  rw [← e,discrepancy,Laws.loss,reference_log w] at w₀
  have l := norm_pos_iff.mpr live.1
  rw [← log_le_iff_le_exp (div_pos l q),log_div l.ne' q.ne']
  linarith only [f.1,t.1,w₀]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
