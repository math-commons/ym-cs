import NormalTaylor
/-!
# The same Taylor order controls the interior error and the exterior polynomial
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
variable {ι : Type*} [Fintype ι] {b : ι → ℂ}

namespace Series
variable (s : Series ι) {m : ℕ}


def fee (m : ℕ) := 2*s.M*(1/2)^m

lemma fee_nn (m : ℕ) : 0 ≤ s.fee m := by
  have := s.nn
  unfold fee
  positivity

theorem remainder (m : ℕ) (y : ι → ℂ) (u : ‖y‖ ≤ s.L) :
    ‖s.f y - (s.T m).eval y‖ ≤ s.fee m := by
  rw [T, Test.eval_total]
  have nn := s.nn
  have a := s.eq y u
  have h := a.summable.sum_add_tsum_nat_add m
  rw [a.tsum_eq] at h
  rw [← h,add_sub_cancel_left]
  have e := (series (M := s.M)).mul_right ((1/2)^m)
  have v (j : ℕ) : ‖(s.p (j+m)).eval y‖ ≤ s.M*(1/2)^j*(1/2)^m := by
    refine (s.cost (j+m) y).trans ?_
    rw [pow_add, ← mul_assoc s.M]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀
      (div_nonneg (norm_nonneg _) s.pos.le) ((div_le_one s.pos).mpr u))
  have d := e.summable.of_nonneg_of_le (fun j => norm_nonneg _) v
  exact (norm_tsum_le_tsum_norm d).trans ((d.tsum_le_tsum v e.summable).trans_eq e.tsum_eq)

theorem exterior (big : 4*(m:ℝ) ≤ s.L^2)
    {x : ι → ℝ} (u : s.L ≤ ‖x‖) {y : ι → ℂ} (v : ‖y‖ ≤ ‖x‖) :
    ‖(s.T m).eval y‖ * bell 1 x ≤ s.fee m * bell (1/2) x := by
  have nn := s.nn
  have r := s.bound m y ((one_le_div s.pos).mpr u)
    (by rw [div_mul_cancel₀ _ s.pos.ne']; exact v)
  refine (mul_le_mul_of_nonneg_right r (bell_pos _ _).le).trans ?_
  rw [fee,mul_assoc (2*s.M), mul_assoc (2*s.M)]
  exact mul_le_mul_of_nonneg_left (tail s.pos big u) (by positivity)

def cut (x : ι → ℝ) : ℂ :=
  if ‖x‖ ≤ s.L then s.f (place 1 x) else 0

theorem estimate (big : 4*(m:ℝ) ≤ s.L^2) (x : ι → ℝ) :
    ‖s.cut x - (s.T m).eval (place 1 x)‖ * bell 1 x ≤ s.fee m * bell (1/2) x := by
  unfold cut
  split
  · next hx =>
    exact mul_le_mul (s.remainder _ _ ((plain_bound x).trans hx))
      (discount x) (bell_pos _ _).le (s.fee_nn m)
  · next hx =>
    rw [zero_sub,norm_neg]
    exact s.exterior big (le_of_not_ge hx) (plain_bound x)

end Series

#print axioms Series.remainder
#print axioms Series.exterior
#print axioms Series.estimate

end YMCS.Normal
