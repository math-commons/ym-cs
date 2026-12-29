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

lemma denominator_floor {W : Laws N} {I J : Laws M}
    (h : I.trace = W.trace) (t : 0 < ‖W.trace‖) (w : W.positive)
    (e : ‖J.trace/I.trace - 1‖ ≤ 1/2) (u : J.mass / W.scale J ≤ exp x) :
    -x-log 2 ≤ discrepancy W (J.loss 1) := by
  rw [h] at e
  have g := norm_sub_norm_le (1:ℂ) (J.trace/W.trace)
  rw [norm_one,norm_sub_rev] at g
  rw [norm_div] at g
  have m : ‖W.trace‖ ≤ 2*J.mass := by
    have b : 1/2 ≤ ‖J.trace‖/‖W.trace‖ := by linarith only [e,g]
    linarith only [(le_div_iff₀ t).mp b,Laws.le_mass J]
  have r := Laws.reference_pos w
  have s : 0 < W.scale J := mul_pos (exp_pos _) r
  have j := log_le_log t (m.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ s).mp u)
    (by norm_num : (0:ℝ) ≤ 2)))
  rw [log_mul (by norm_num) (mul_pos (exp_pos _) s).ne',
    log_mul (exp_pos _).ne' s.ne',Laws.scale,log_mul (exp_pos _).ne' r.ne',
    log_exp,log_exp] at j
  rw [discrepancy]
  linarith only [j]

lemma half_exp {x : ℝ} (w : 1 ≤ x) : exp (-x) ≤ 1/2 := by
  rw [Real.exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
  norm_num
  linarith only [w,add_one_le_exp x]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
