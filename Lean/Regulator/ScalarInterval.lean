import ScalarFloor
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

def Band (p : Setup l τ k) (D A : ℝ) (M : Shape) (F x : ℝ) :=
  -tiltPrice p D M F - 2*log 2 - Forest.roofLog M p.C D (√F) ≤ x ∧
    x ≤ A*(Forest.count M/F^3) + 15*p.transport*(Forest.count M/F^3)*F -
      Forest.floorLog M p.C 0 D (√F)

lemma range_at {W : Laws N} {I J : Laws M}
    (q : 0 < ‖W.trace‖) (w : W.positive) (g : W.good)
    (h : Forest.BallPair J F p.C p.c₀ p.t₀) (a : Forest.Prices p.c₀ D)
    (b : 1 ≤ F) (v : Run W I J)
    (s : Comparison.Saved W J (d*F)) (u : 8 ≤ d*F)
    (live : J.live 1) (t : I.trace = W.trace) (c : I.Accurate J (d/32*F))
    (r : J.mass / W.scale J ≤ exp (tiltPrice p D M F))
    (y : discrepancy W (J.loss 1) ≤
      A*(Forest.count M/F^3) + 15*p.transport*(Forest.count M/F^3)*F) :
    Band p D A M F (log ‖J.a 1/W.trace‖) := by
  obtain ⟨f,j⟩ := h.calibrate a b p.power.le v g w s (half_exp (by linarith))
  have x := denominator_floor t q w (c.2.1.trans (half_exp (by linarith))) r
  rw [discrepancy,Laws.loss,reference_log w] at x y
  rw [Band,norm_div,log_div (norm_ne_zero_iff.mpr live.1) q.ne']
  constructor
  · linarith only [f.2,j.2,x]
  · linarith only [f.1,j.1,y]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
