import MirrorPressure
/-!
# A nonnegative face weight with arbitrary exponential growth up to half the action
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

variable {c : ℝ} {a : ℝ → ℝ}

structure Charge (β c : ℝ) (a : ℝ → ℝ) : Prop where
  cont : Continuous a
  lo : ∀ x, 0 ≤ a x
  hi : ∀ x, 0 ≤ x → a x ≤ exp (β/2*x - c)

lemma Charge.boosted {t : ℝ} (v : Charge β (c+t) a) : Charge β c (boost t a) := by
  refine ⟨continuous_const.mul v.cont,fun x => mul_nonneg (exp_pos _).le (v.lo x),fun x u => ?_⟩
  refine (mul_le_mul_of_nonneg_left (v.hi x u) (exp_pos t).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem Charge.all (v : Charge β c a) (b : 0 ≤ β) (s : Pattern N) (U : Field N) :
    Torus.gauge (β/2) U * product true a s U ≤ exp (-(c*count s)) := by
  rw [Torus.gauge,← sum_mark,count,Nat.cast_sum,mul_sum,mul_sum,← sum_neg_distrib,
    ← sum_neg_distrib,Real.exp_sum,Real.exp_sum,product,← prod_mul_distrib]
  refine prod_le_prod (fun e _ => mul_nonneg (exp_pos _).le ?_) (fun e _ => ?_)
  · unfold atMark
    split
    · exact v.lo _
    · exact zero_le_one
  unfold atMark
  cases h : s e
  · simpa using (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (div_nonneg b (by norm_num : (0:ℝ) ≤ 2))
      (mark_nn true e U))))
  simp only [↓reduceIte,Bool.toNat_true,Nat.cast_one,mul_one]
  refine (mul_le_mul_of_nonneg_left (v.hi _ (mark_nn true e U)) (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem Charge.weight (v : Charge β c a) (b : 0 ≤ β) (s : Pattern N) (U : Field N) :
    weighted β true a s U ≤ exp (-(c * count s)) * Torus.gauge (β/2) U := by
  have e : Torus.gauge β U = Torus.gauge (β/2) U * Torus.gauge (β/2) U := by
    rw [Torus.gauge,Torus.gauge,← Real.exp_add]
    congr 1
    ring
  rw [weighted,e,mul_assoc,mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (v.all b s U) (gauge_pos _ _).le

#print axioms Charge.boosted
#print axioms Charge.all
#print axioms Charge.weight

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
