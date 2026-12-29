import ScalarGeometry
import ScalarScale
import ScalarPrice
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

lemma CenteredRange.area (s : CenteredRange p γ D σ T₀)
    (r : Along p (p.dataAt γ D)) (h : 0 < σ) (u : 0 < a) :
    ∀ᶠ F in atTop, ∀ {M : Shape}, SideFloor a F M →
      ∀ n x, AtCenter p γ D M F n x →
        |x - Forest.count M*centerPrice p γ D σ T₀ F n| ≤ area M/F^2 := by
  filter_upwards [height h u T₀,eventually_ge_atTop p.B] with F g y M b n x v
  obtain ⟨i,_,t⟩ := exists_min_image univ (fun j => (M j).val) univ_nonempty
  have c : SideFloor 1 (M i).val M := by
    intro j
    rw [one_mul]
    exact_mod_cast t _ (mem_univ j)
  obtain ⟨w,z,e⟩ := g _ (b i)
  have m := s.absolute r y w z c v
  have f : 0 < F := zero_lt_one.trans_le (p.large.trans y)
  refine m.trans ?_
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (e.trans (inverse_floor M i)) (Forest.count_pos M).le

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
