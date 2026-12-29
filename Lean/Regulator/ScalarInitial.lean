import ScalarGeometry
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

def originalPrice (l : ℕ+) (k : ℤ) (F : ℝ) (n : ℕ) :=
  ((l.val:ℝ)^n)^3 * bulkPrice (ObservationGrid.bare k (F*l.val^n))

lemma price_source (l : ℕ+) (k : ℤ) (F : ℝ) (n : ℕ) (M : Shape) :
    rawLog l k M F n - Forest.count M * originalPrice l k F n =
      Bridge.Chart.extra (ObservationGrid.bare k (F*l.val^n)) (inputGrid l n M) := by
  rw [rawLog,originalPrice,Bridge.Chart.extra,input_count]
  unfold ObservationGrid.bare
  ring

lemma size_at {δ : ℝ} (j : 0 < δ) (t : 1/δ < F)
    (f : 0 < F) (l : ℕ+) (n : ℕ) :
    1/(F*(l.val:ℝ)^n) < δ := by
  have e : (1:ℝ) ≤ l.val := by exact_mod_cast l.property
  have m := le_mul_of_one_le_right f.le (one_le_pow₀ e (n := n))
  rw [div_lt_iff₀ (by positivity)]
  exact lt_of_lt_of_le (by rw [mul_comm]; exact (div_lt_iff₀ j).mp t)
    (mul_le_mul_of_nonneg_left m j.le)

lemma choice_beta (f : 0 < F) : beta 4 (1/F) = F := by
  unfold beta
  field_simp

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
