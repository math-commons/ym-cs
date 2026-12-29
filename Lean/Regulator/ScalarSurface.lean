import ScalarRelative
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

/-- The price includes the original signed normalization. The error
is charged only to the area of the physical torus. -/
def SurfacePrice (p : Setup l τ k) (γ D : ℝ) (w : ℝ → ℕ → ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∀ᶠ F in atTop, ∀ {M : Shape}, SideFloor a F M →
    ∀ n {J : Laws M}, ReadAt p γ D M F n J →
      |log ‖removed l k F n J‖ - Forest.count M*w F n| ≤ C*(area M/F^2)

theorem price_signed (hl : 16 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (r : Along p (p.dataAt γ D)) (surf : SurfaceBound k) :
    ∃ w, SurfacePrice p γ D w := by
  obtain ⟨σ,T,u,s⟩ := price_window hl ht budget
  refine ⟨fun F n => centerPrice p γ D σ T F n - originalPrice l k F n,?_⟩
  intro a v
  obtain ⟨C,q,h⟩ := price_area l k surf v
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [h,s.area r u v,eventually_gt_atTop (0:ℝ)] with F x y f M b n J z
  rw [z.recover f budget]
  exact finite_diff (y b n _ ⟨J,z,rfl⟩) (x b n)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
