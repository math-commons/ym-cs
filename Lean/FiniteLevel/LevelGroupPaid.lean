import LevelGroupBill
/-!
# All needed convergence from the finite incidence inequalities
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Group
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
def Paid (D : ℝ) := ∀ (F : Finset α) i, (∑ a ∈ F, due T c i a) ≤ D

omit [Fintype ι] in
lemma nn (i : ι) (a : α) : 0 ≤ due T c i a := by
  unfold due Weak.bill
  split <;> positivity

lemma hits (a : α) : ‖c a‖ ≤ ∑ i, due T c i a := by
  obtain ⟨i,hi⟩ := T.some a
  refine le_trans ?_ (single_le_sum (fun i _ => nn T c i a) (mem_univ i))
  rw [due,if_pos hi,Weak.bill]
  have x : 1 ≤ ((T.S a).card : ℝ) := by exact_mod_cast (T.some a).card_pos
  exact (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ (4:ℝ)^(T.S a).card from
    one_le_pow₀ (by norm_num))).trans (le_mul_of_one_le_left (by positivity) (by nlinarith))

variable {T c}

omit [Fintype ι] in
lemma Paid.each (h : Paid T c C) (i : ι) : Summable (due T c i) :=
  summable_of_sum_le (nn T c i) (fun F => h F i)

theorem Paid.abs (h : Paid T c C) : Summable (fun a => ‖c a‖) :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (hits T c)
    (summable_sum fun i _ => h.each i)

theorem Paid.bound (hr : 0 < r) (h : Paid T c (ε*r^2)) (i : ι) :
    Source.bill (collect T c hr h.abs) i ≤ ε := by
  rw [← mul_le_mul_iff_left₀ (show 0 < r^2 by positivity),bill_eq T c hr h.abs i (h.each i)]
  exact (h.each i).tsum_le_of_sum_le fun F => h F i

#print axioms Paid.abs
#print axioms Paid.bound

end Group

end YMCS.Level.PureGuard
