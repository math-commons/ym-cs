import PatternDense
/-!
# Exponential scaling and unnormalized suppression of continuous face marks
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

open LocalDet

structure Bad (a : ℝ → ℝ) (r : ℝ) : Prop where
  cont : Continuous a
  lo : ∀ x, 0 ≤ a x
  hi : ∀ x, a x ≤ 1
  zero : ∀ x, x < r → a x = 0

def boost (t : ℝ) (a : ℝ → ℝ) (x : ℝ) := exp t * a x

lemma scaling (t : ℝ) (a : ℝ → ℝ) (s : Pattern N) (U : Field N) :
    product true (boost t a) s U = exp (t * count s) * product true a s U := by
  unfold product count
  rw [Nat.cast_sum,mul_sum,Real.exp_sum,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  cases h : s e <;> simp [atMark,h,boost]

lemma scaled_score (β : ℝ) (k : ℤ) (t : ℝ) (a : ℝ → ℝ) (s : Pattern N) :
    score β k true (boost t a) s = exp (t * count s) * score β k true a s := by
  have u : amplitude k (weighted β true (boost t a) s) =
      (exp (t * count s) : ℂ) * amplitude k (weighted β true a s) := by
    unfold amplitude
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U => ?_)
    simp only [weighted,scaling,Complex.ofReal_mul]
    ring
  rw [score,u,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  rfl

variable {a : ℝ → ℝ} {r β : ℝ} {k : ℤ}

lemma prod_nn (p : Bool) (lo : ∀ x, 0 ≤ a x) (s : Pattern N) (U : Field N) :
    0 ≤ product p a s U := by
  refine prod_nonneg fun e _ => ?_
  unfold atMark
  split
  · exact lo _
  · exact zero_le_one

lemma single_cost (h : Bad a r) {m : ℝ} (w : 0 ≤ m) (s : Pattern N)
    (U : Field N) (e : Place N) :
    exp (-(m * mark true e U)) * atMark true a s U e ≤ exp (-(m*r*(s e).toNat)) := by
  unfold atMark
  cases d : s e
  · simpa using (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg w (mark_nn true e U))))
  · simp only [↓reduceIte,Bool.toNat_true,Nat.cast_one,mul_one]
    by_cases t : mark true e U < r
    · rw [h.zero _ t,mul_zero]; exact (exp_pos _).le
    exact (mul_le_of_le_one_right (exp_pos _).le (h.hi _)).trans
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_of_not_gt t) w)))

theorem all_cost (h : Bad a r) {m : ℝ} (w : 0 ≤ m) (s : Pattern N) (U : Field N) :
    exp (-(m * energy U)) * product true a s U ≤ exp (-(m*r*count s)) := by
  rw [← sum_mark,count,Nat.cast_sum,mul_sum,mul_sum,← sum_neg_distrib,← sum_neg_distrib,
    Real.exp_sum,Real.exp_sum,product,← prod_mul_distrib]
  refine prod_le_prod (fun e _ => mul_nonneg (exp_pos _).le ?_) (fun e _ => single_cost h w s U e)
  unfold atMark
  split
  · exact h.lo _
  · exact zero_le_one

end SiteCut

#print axioms SiteCut.scaling
#print axioms SiteCut.scaled_score
#print axioms SiteCut.prod_nn
#print axioms SiteCut.single_cost
#print axioms SiteCut.all_cost

end FiveBox
end YMCS.Marked.FiniteLevel
