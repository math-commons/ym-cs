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

lemma height (s : 0 < σ) (q : 0 < a) (T₀ : ℝ) :
    ∀ᶠ F in atTop, ∀ T : ℝ, a*F ≤ T →
      T₀ ≤ T ∧ F ≤ exp (σ*T/2) ∧ F^2*exp (-(σ*T)) ≤ 1/T := by
  have u : Tendsto (fun F : ℝ => a*F) atTop atTop := tendsto_id.const_mul_atTop q
  have f := (eventually_ge_atTop T₀).and
    ((polynomial (half_pos s) (1/a) 1).and (polynomial s ((1/a)^2) 3))
  obtain ⟨X,r⟩ := eventually_atTop.mp f
  filter_upwards [u.eventually (eventually_ge_atTop X),eventually_gt_atTop (0:ℝ)]
    with F h b T e
  obtain ⟨z,j,k⟩ := r T (h.trans e)
  have t : 0 < T := lt_of_lt_of_le (mul_pos q b) e
  have v : F ≤ 1/a*T := by rwa [one_div,le_inv_mul_iff₀ q]
  refine ⟨z,v.trans (by simpa [div_mul_eq_mul_div] using j),?_⟩
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) t,one_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.le v 2) t.le)
    (le_trans (le_of_eq (by ring)) k)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
