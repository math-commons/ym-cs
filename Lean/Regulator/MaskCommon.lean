import MaskWindow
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

/-- A single upper law suffices. It is not required to satisfy the small
volume condition for returning to its own original trace. -/
theorem CenterWindow.common (w : CenterWindow p γ D a σ F)
    (r : Along p (p.dataAt γ D)) (h : p.B ≤ F)
    (x : SideFloor a F M) (y : SideFloor a F N) {I : Laws M} {J : Laws N}
    (i : ReadAt p γ D M F n I) (j : ReadAt p γ D N F n J) :
    |log ‖I.a 1‖ - count M/count N * log ‖J.a 1‖| ≤ count M*(2*exp (-(σ*F))) := by
  obtain ⟨z,g⟩ := r.upper h n (Rect.common M N)
  have q : Observed p (p.dataAt γ D) (Rect.common M N) F n (z n) := ⟨z,g.end_point,rfl⟩
  obtain ⟨B,A,t,_⟩ := q.path
  have e := w (Rect.first M N) x n i (J := B) ⟨A,t⟩
  have f := w (Rect.second M N) y n j (J := B) ⟨A,t⟩
  apply total
  rw [abs_le] at e f ⊢
  constructor <;> linarith only [e,f]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
