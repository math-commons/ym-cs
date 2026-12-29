import ScalarPair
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

lemma small_surface (v : 0 < a) (q : 0 < C) :
    ∀ᶠ F : ℝ in atTop, ∀ {M : Shape}, SideFloor a F M → C/F^2*reciprocal M ≤ 1 := by
  have t : Tendsto (fun x : ℝ => C/x^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  filter_upwards [higher 1 v,t.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/3 by norm_num))] with F g e M b
  have h (i : Axis) : 1/((M i).val:ℝ) ≤ 1 := div_le_self zero_le_one (g.trans (b i))
  have y : reciprocal M ≤ 3 := by unfold reciprocal; linarith only [h 0,h 1,h 2]
  have z := le_trans (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ C/F^2))
    (mul_le_mul_of_nonneg_right e.le (by norm_num))
  exact z.trans (by norm_num)

lemma near {x y z A : ℝ} (h : |x-y| ≤ 1) (t : |x-z| ≤ A) :
    |y-z| ≤ A+1 := by
  rw [abs_le] at h t ⊢
  constructor <;> linarith

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
