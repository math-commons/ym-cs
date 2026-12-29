import ScalarInterval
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

lemma volume_losses {N : ℝ} (f : 1 ≤ F) (b : 1 ≤ N) :
    N/F^3 ≤ N ∧ N/F^3*F ≤ N := by
  have p := zero_lt_one.trans_le f
  have q := zero_le_one.trans b
  constructor
  · exact div_le_self q (one_le_pow₀ f)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ f (by norm_num)) q

lemma center_tilt (v : Forest.Prices p.c₀ D) (M : Shape) (f : 1 ≤ F) :
    tiltPrice p D M F ≤ (|p.base|+p.slope D)*Forest.count M := by
  have g := Forest.count_ge M
  rw [tiltPrice,add_mul,mul_assoc]
  exact add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) g))
    (mul_le_mul_of_nonneg_left (volume_losses f g).2 (slope_nn v))

lemma center_fee (p : Setup l τ k) (M : Shape) (f : 1 ≤ F) (v : 0 ≤ A) :
    A*(Forest.count M/F^3) + 15*p.transport*(Forest.count M/F^3)*F ≤
      (A+15*p.transport)*Forest.count M := by
  have g := volume_losses f (Forest.count_ge M)
  rw [add_mul,mul_assoc (15*p.transport)]
  exact add_le_add (mul_le_mul_of_nonneg_left g.1 v)
    (mul_le_mul_of_nonneg_left g.2 (mul_nonneg (by norm_num) (transport_nn p)))

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
