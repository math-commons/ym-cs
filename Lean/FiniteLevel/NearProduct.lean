import PatternCost
/-!
# Controlling the phase of a product close to one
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

namespace Near
open Matrix LocalDet
open scoped Matrix.Norms.L2Operator

lemma error_mul (x y : ℂ) :
    ‖x*y-1‖+1 ≤ (‖x-1‖+1)*(‖y-1‖+1) := by
  have a : ‖x‖ ≤ ‖x-1‖+1 := by
    simpa using norm_add_le (x-1) 1
  have b := mul_le_mul_of_nonneg_right a (norm_nonneg (y-1))
  have c := norm_add_le (x*(y-1)) (x-1)
  rw [show x*(y-1)+(x-1)=x*y-1 by ring,norm_mul] at c
  linarith only [c,b]

lemma error_pow (x : ℂ) (n : ℕ) : ‖x^n-1‖+1 ≤ (‖x-1‖+1)^n := by
  induction n with
  | zero => simp
  | succ n a =>
    rw [pow_succ,pow_succ]
    exact (error_mul _ _).trans (mul_le_mul_of_nonneg_right a (by positivity))

lemma error_product {s : Multiset ℂ} {t : ℝ} (h : ∀ x ∈ s, ‖x-1‖ ≤ t) :
    ‖s.prod - 1‖ + 1 ≤ exp (s.card * t) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s a =>
    have b := a fun y p => h y (Multiset.mem_cons_of_mem p)
    have v := (add_le_add_left (h x (Multiset.mem_cons_self _ _)) 1).trans
      (Real.add_one_le_exp _)
    rw [Multiset.prod_cons,Multiset.card_cons,Nat.cast_add_one,add_mul,one_mul,
      Real.exp_add,mul_comm _ (Real.exp t)]
    exact (error_mul _ _).trans (mul_le_mul v b (by positivity) (exp_pos _).le)

lemma quarter {x : ℂ} {t : ℝ} (a : ‖x-1‖ + 1 ≤ exp t) (b : t ≤ 1/4) :
    ‖x-1‖ ≤ 1/2 := by
  have v := (a.trans (Real.exp_le_exp.mpr b)).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  linarith

end Near

end SiteCut

#print axioms SiteCut.Near.error_mul
#print axioms SiteCut.Near.error_pow
#print axioms SiteCut.Near.error_product
#print axioms SiteCut.Near.quarter

end FiveBox
end YMCS.Marked.FiniteLevel
