import ScalarReference
import ScalarTransfer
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

variable {w : ℝ → ℕ → ℝ}

def Three (w : ℝ → ℕ → ℝ) :=
  ∃ B : ℝ, ∀ᶠ F in atTop, ∀ n, |w F n - 3*log F| ≤ B

theorem SurfacePrice.three (h : SurfacePrice p γ D w) (s : OnePrice p γ D) : Three w := by
  obtain ⟨a,B,u,v⟩ := s
  obtain ⟨C,c,g⟩ := h _ u
  refine ⟨B+1,?_⟩
  filter_upwards [v,g,small_surface u c] with F t r q n
  obtain ⟨M,J,x,y,z⟩ := t n
  exact near ((to_rate (r x n y)).trans (q x)) z

def Leading (p : Setup l τ k) (γ D : ℝ) :=
  ∃ B : ℝ, ∀ a : ℝ, 0 < a → ∀ᶠ F in atTop, ∀ {M : Shape}, SideFloor a F M →
    ∀ n {J : Laws M}, ReadAt p γ D M F n J →
      |log ‖removed l k F n J‖/Forest.count M - 3*log F| ≤ B

theorem SurfacePrice.leading (h : SurfacePrice p γ D w) (s : Three w) : Leading p γ D := by
  obtain ⟨B,v⟩ := s
  refine ⟨B+1,?_⟩
  intro a u
  obtain ⟨C,c,g⟩ := h _ u
  filter_upwards [v,g,small_surface u c] with F t r q M x n J y
  exact near (by rw [abs_sub_comm]; exact (to_rate (r x n y)).trans (q x)) (t n)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
