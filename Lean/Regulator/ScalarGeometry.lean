import BulkUniform
import MaskPressure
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

lemma inverse_floor (M : Shape) (i : Axis) : 1/((M i).val:ℝ) ≤ reciprocal M := by
  let u : Axis → ℝ := fun j => 1/(M j).val
  have a (j) : 0 ≤ u j := by unfold u; positivity
  change u i ≤ u 2 + u 0 + u 1
  fin_cases i
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (a 2)) (a 1)
  · exact le_add_of_nonneg_left (add_nonneg (a 2) (a 0))
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (a 0)) (a 1)

lemma scaled_area (M : Shape) (l : ℕ+) (n : ℕ) :
    area (inputGrid l n M) = ((l.val:ℝ)^n)^2*area M := by
  have x : 0 < (l.val:ℝ)^n := by positivity
  rw [area,area,input_count]
  unfold reciprocal
  simp only [input_size,Nat.cast_mul,Nat.cast_pow]
  field_simp

lemma input_trim (q : 0 < F) (p : SideFloor a F M) (l : ℕ+) (n : ℕ) :
    trim a (1/(F*(l.val:ℝ)^n)) (inputGrid l n M) := by
  intro i
  rw [one_div,le_inv_mul_iff₀ (by positivity),input_size,Nat.cast_mul,Nat.cast_pow]
  rw [mul_comm F,mul_assoc,mul_comm F]
  exact mul_le_mul_of_nonneg_left (p i) (by positivity)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
