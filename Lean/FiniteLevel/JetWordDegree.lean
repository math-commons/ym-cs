import JetWordLog
import Background

/-!
# Removing the word variables retains the full gain above threshold

Combining several exponential words can only increase the sum of their
capped orders relative to capping the combined order once.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace YMCS.Curvature.WordBound
open OrderedExp Occurrence

variable {α : Type}

def rank (p : α → ℕ) : (α →₀ ℕ) →+ ℕ where
  toFun m := m.sum fun a n => p a * n
  map_zero' := by simp
  map_add' m n := Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

lemma single_rank (p : α → ℕ) (a : α) : rank p (Finsupp.single a 1) = p a := by
  change (Finsupp.single a (1:ℕ)).sum _ = _
  rw [Finsupp.sum_single_index (mul_zero _),mul_one]

lemma joint_rank (p : α → ℕ) (m : Index α) :
    rank p (Background.total counts m) = ∑ w ∈ m.support, m w * order p w := by
  rw [Background.total,map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_nsmul,smul_eq_mul,counts,map_sum]
  simp only [single_rank,order]

lemma min_sum {β : Type} (f : β → ℕ) (d : ℕ) (F : Finset β) :
    min d (∑ i ∈ F, f i) ≤ ∑ i ∈ F, min d (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F h ih =>
    rw [sum_insert h,sum_insert h]
    omega

lemma count_le (p : α → ℕ) (d : ℕ) (m : Index α) :
    min d (rank p (Background.total counts m)) ≤
      ∑ w ∈ m.support, min d (order p w) * m w := by
  rw [joint_rank]
  refine (min_sum _ d _).trans (sum_le_sum fun w hw => ?_)
  have e := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw)
  rcases le_total d (order p w) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (Nat.le_mul_of_pos_right _ e)
  · rw [min_eq_right h,mul_comm (order p w)]
    exact min_le_right _ _

variable {b : ℝ} (hb : 1 ≤ b) (p : α → ℕ) (d : ℕ)

include hb in
theorem gain (m : Index α) :
    b^min d (rank p (Background.total counts m)) * ‖power (rebate p b d) m‖ ≤ 1 := by
  have h := zero_lt_one.trans_le hb
  simp only [Occurrence.power,Finsupp.prod,norm_prod,norm_pow,rebate,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,weight,abs_of_pos h,inv_pow,prod_inv_distrib,← pow_mul,prod_pow_eq_pow_sum]
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact pow_le_pow_right₀ hb (count_le p d m)

end YMCS.Curvature.WordBound
end
