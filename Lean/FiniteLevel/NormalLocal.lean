import NormalRemainder
/-!
# Uniform signed normal estimate from one analytic ball of radius twice the real cutoff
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


open Real
variable {K B : ℝ} {z : ℂ}

lemma doubled (big : 4*(m:ℝ) ≤ s.L^2)
    (hz : ‖z‖ ≤ 2*s.M) (u : ∀ y, ‖y‖ ≤ s.L → ‖s.f y-z‖ ≤ B)
    (x : ι → ℝ) (y : ι → ℂ) (v : ‖y‖ ≤ ‖x‖) :
    ‖(s.T m).eval y-z‖ * bell 1 x ≤ B * bell 1 x + 2 * s.fee m * bell (1/2) x := by
  have e := s.fee_nn m
  have i := (bell_pos 1 x).le
  have j := (bell_pos (1/2) x).le
  rcases le_total ‖x‖ s.L with h|h
  · have a := s.remainder m y (v.trans h)
    rw [norm_sub_rev] at a
    have g := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add a (u y (v.trans h)))
    linarith only [mul_le_mul_of_nonneg_right g i,
      mul_le_mul_of_nonneg_left (discount x) e, mul_nonneg e j]
  · have a := s.exterior big h v
    have t := one_le_pow₀ ((one_le_div s.pos).mpr h) (n := m)
    have g : ‖z‖ ≤ 2*s.M*(‖x‖/s.L)^m := hz.trans (le_mul_of_one_le_right
      (by have := s.nn; positivity) t)
    have d : ‖z‖ * bell 1 x ≤ s.fee m * bell (1/2) x := by
      refine (mul_le_mul_of_nonneg_right g i).trans ?_
      rw [fee,mul_assoc (2*s.M),mul_assoc (2*s.M)]
      exact mul_le_mul_of_nonneg_left (tail s.pos big h) (by have := s.nn; positivity)
    have t0 := (norm_nonneg _).trans (u 0 (by simpa using s.pos.le))
    linarith only [a,d,mul_nonneg t0 i,
      mul_le_mul_of_nonneg_right (norm_sub_le ((s.T m).eval y) z) i]

theorem local_bound (big : 4*(m:ℝ) ≤ s.L^2)
    (hk : 1 ≤ K) (h : ∀ i, (b i).re = 1) (ub : ∀ i, ‖b i‖ ≤ K)
    (hf : Integrable (fun x => s.cut x * weight b x))
    (hz : ‖z‖ ≤ 2*s.M) (u : ∀ y, ‖y‖ ≤ s.L → ‖s.f y-z‖ ≤ B) :
    ‖mean b s.cut - z‖ ≤ B + 2*(2*s.fee m)*(√(2*K))^Fintype.card ι := by
  have e := s.fee_nn m
  refine leading hk (by positivity) h ub hf (s.T m) z ?_ ?_
  · exact fun x => (s.estimate big x).trans
      (mul_le_mul_of_nonneg_right (by linarith only [e]) (bell_pos _ _).le)
  · exact fun x => s.doubled big hz u x _ (place_bound (fun i => (h i).ge) x)

end Series

#print axioms Series.doubled
#print axioms Series.local_bound

end YMCS.Normal
