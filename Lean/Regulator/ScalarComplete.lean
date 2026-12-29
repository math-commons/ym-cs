import ScalarLeading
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

/-- The same unmarked regulator, cover, signed surface and center
estimates. The constant in Leading precedes the choice of physical side
floor. Only the threshold on the inverse coupling depends on that floor. -/
def FullComparison (p : Setup l τ k) (γ D : ℝ) :=
  Masked p γ D ∧ Leading p γ D ∧ ∃ w, SurfacePrice p γ D w ∧ Three w

theorem complete_scalar (h : TestedCoupled l τ k) (hl : 32 ≤ l.val) (ht : 0 < τ)
    (v : SurfaceBound k) :
    ∃ (p : Setup l τ k) (γ D : ℝ), FullComparison p γ D := by
  obtain ⟨q,γ,A,C,μ,w,ready⟩ := setup_both h
  obtain ⟨p,m,f,b,r⟩ := choose_inner w ready
  obtain ⟨_,_,_,_,_,s⟩ := r.ready_along hl ht b
  have x := physical hl ht b s
  obtain ⟨y,u⟩ := price_signed (by omega) ht b s.2.1 v
  have z := u.three (x.cube_price (by omega) s)
  exact ⟨p,γ,A,⟨x,_,control hl ht b s f⟩,u.leading z,y,u,z⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
