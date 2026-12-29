import ScalarWindow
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

open Torus.ObservationGrid (bare trim SurfaceBound)
open Torus.Bridge.Chart (bulkPrice extra area reciprocal)

def AdmissibleCenter (p : Setup l τ k) (γ D : ℝ)
    (σ T₀ F : ℝ) (n : ℕ) (T x : ℝ) :=
  T₀ ≤ T ∧ F ≤ exp (σ*T/2) ∧
    ∃ M u, SideFloor 1 T M ∧ AtCenter p γ D M F n u ∧ x = u/Forest.count M

theorem CenteredRange.meet (s : CenteredRange p γ D σ T₀) (r : Along p (p.dataAt γ D)) (f : p.B ≤ F)
    (u : AdmissibleCenter p γ D σ T₀ F n T₁ x) (v : AdmissibleCenter p γ D σ T₀ F n T₂ y) :
    x-exp (-(σ*T₁)) ≤ y+exp (-(σ*T₂)) := by
  obtain ⟨a,b,M,x,v₁,v₂,rfl⟩ := u
  obtain ⟨c,d,N,y,w₁,w₂,rfl⟩ := v
  obtain ⟨z,g⟩ := r.upper f n (Rect.common M N)
  have q : Observed p (p.dataAt γ D) (Rect.common M N) F n (z n) := ⟨z,g.end_point,rfl⟩
  obtain ⟨J,A,t,_⟩ := q.path
  have j : AtCenter p γ D (Rect.common M N) F n (log ‖J.a 1‖) := ⟨J,⟨A,t⟩,rfl⟩
  have l := (abs_le.mp (s _ a _ b (Rect.first M N) v₁ n _ _ v₂ j)).2
  have h := (abs_le.mp (s _ c _ d (Rect.second M N) w₁ n _ _ w₂ j)).1
  linarith only [l,h]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
