import LoopMarkedFourthTrace

/-!
# Absolute and sign control on the connected fourth correction due to clipping
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)

variable {ι : Type} [Fintype ι]
open scoped RealInnerProductSpace

variable (P Q : Map ι)

lemma pair_nn : 0 ≤ pairing P P := sum_nonneg (fun _ _ => mul_self_nonneg _)

include hr

lemma cross_sign :
    clippedCross P Q r ≤ 3/2 * (pairing P Q)^2 := by
  have d := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (kurtosis_sign hr) (by norm_num : (0:ℝ) ≤ 4))
    (coincident_nn P Q)
  have a := pow_le_one₀ (factor_bounds hr).1 (factor_bounds hr).2.1.le (n:=2)
  have b := mul_le_mul_of_nonneg_right a (sq_nonneg (pairing P Q))
  unfold clippedCross
  linarith

lemma factor_square :
    1 - (factor r)^2 ≤ 128/(3*r^2) := by
  have a := (le_abs_self _).trans (factor_bounds hr).2.2.2
  calc
    _ ≤ 2*(1-factor r) := by nlinarith [sq_nonneg (1-factor r)]
    _ ≤ 2*(64/(3*r^2)) := by linarith
    _ = _ := by ring

theorem cross_loss :
    |clippedCross P Q r - 3/2*(pairing P Q)^2| ≤
      704/(3*r^2) * (pairing P P * pairing Q Q) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (cross_sign hr P Q))]
  have a := (mul_le_mul_of_nonneg_right (factor_square hr) (sq_nonneg (pairing P Q))).trans
    (mul_le_mul_of_nonneg_left (square_pair P Q) (by positivity))
  have e := (neg_le_abs _).trans (kurtosis_price hr).2
  have b := (mul_le_mul_of_nonneg_right e (coincident_nn P Q)).trans
    (mul_le_mul_of_nonneg_left (coincident_le P Q) (by positivity))
  have y : 704/(3*r^2) = 3/2 * (128/(3*r^2)) + (2048/(3*r^2))/4 := by ring
  rw [y]
  unfold clippedCross
  linarith only [a,b]

#print axioms pair_nn
#print axioms cross_sign
#print axioms factor_square
#print axioms cross_loss
end YMCS.Torus.WilsonLoop.Marked.Ball
