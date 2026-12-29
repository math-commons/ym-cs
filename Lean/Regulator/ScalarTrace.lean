import ScalarInitial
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

theorem price_area (l : ℕ+) (k : ℤ) (s : SurfaceBound k) (u : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ F in atTop, ∀ {M : Shape}, SideFloor a F M → ∀ n,
      |rawLog l k M F n - Forest.count M * originalPrice l k F n| ≤ C*(area M/F^2) := by
  obtain ⟨C,δ,h,v,g⟩ := s 4 a (by norm_num) u
  refine ⟨C,h,?_⟩
  filter_upwards [eventually_gt_atTop (1/δ),eventually_gt_atTop (0:ℝ)] with F t f M b n
  have w := g (by positivity) (size_at v t f l n) _ (input_trim f b l n)
  rw [choice_beta (by positivity),scaled_area] at w
  rw [price_source,abs_of_nonneg w.1]
  refine w.2.trans_eq ?_
  field_simp

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
