import KernelRows
import Mathlib.Algebra.Ring.GeomSum

/-!
# Noncommuting perturbation of a matrix with summable powers

No bound less than one is needed on a single absolute row.
-/

namespace YMCS.PowerRows
open KernelRows SpatialCost Finset
noncomputable section

theorem split {R : Type*} [Ring R] (x y : R) (n : ℕ) :
    (x+y)^(n+1) = x^(n+1) + ∑ i ∈ range (n+1), x^i * y * (x+y)^(n-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ,ih,add_mul,sum_mul]
    conv_rhs => rw [sum_range_succ,Nat.sub_self,pow_zero,mul_one,add_comm (∑ i ∈ range (n+1), _),
      ← add_assoc, pow_succ x (n+1),
      ← mul_add]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have le := mem_range.mp hi
    rw [mul_assoc (x^i*y),← pow_succ,show n+1-i=n-i+1 by omega]

theorem budget (C q e : ℝ) (n : ℕ) :
    C*q^(n+1) + (∑ i ∈ range (n+1), C*q^i * e * (C*(q+C*e)^(n-i))) =
      C*(q+C*e)^(n+1) := by
  have h := geom_sum₂_mul q (q+C*e) (n+1)
  simp only [Nat.add_sub_cancel] at h
  rw [show q-(q+C*e) = -(C*e) by ring] at h
  have t : ∑ i ∈ range (n+1), C*q^i * e * (C*(q+C*e)^(n-i)) =
      C * ((∑ i ∈ range (n+1), q^i*(q+C*e)^(n-i)) * (C*e)) := by
    rw [sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [t]
  rw [mul_neg] at h
  linear_combination -C*h

variable {I M : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid M]
  {g : Geometry I M} {A E : Matrix I I (AbsoluteSeries.A M)} {C q e : ℝ}

theorem decay (hc : 0 ≤ C) (hq : 0 ≤ q) (he : 0 ≤ e)
    (h : ∀ n : ℕ, Rows g (A^n) (C*q^n)) (p : Rows g E e) (n : ℕ) :
    Rows g ((A+E)^n) (C*(q+C*e)^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using h 0
    | succ n =>
      rw [split,budget C q e n |>.symm]
      refine pair (h _) (assemble _ _ _ fun i _ => ?_)
      exact product (product (h i) p he) (ih (n-i) (by omega)) (by positivity)

theorem functions (hc : 0 ≤ C) (hq : 0 ≤ q) (he : 0 ≤ e)
    (h : ∀ n : ℕ, Rows g (A^n) (C*q^n)) (p : Rows g E e)
    (lt : q+C*e < 1) (f : ℕ → ℝ) (small : ∀ n, |f n| ≤ 1) :
    ∃ V, HasSum (fun n => f n • (A+E)^n) V ∧ Rows g V (C*(1-(q+C*e))⁻¹) := by
  refine series ((hasSum_geometric_of_lt_one (by positivity) lt).mul_left C) (fun n => ?_)
  refine mono (scale (decay hc hq he h p n) (f n)) ?_
  exact mul_le_of_le_one_left (by positivity) (small n)

theorem change (hc : 0 ≤ C) (hq : 0 ≤ q) (he : 0 ≤ e)
    {B : Matrix I I (AbsoluteSeries.A M)}
    (h : ∀ n : ℕ, Rows g (A^n) (C*q^n))
    (k : ∀ n : ℕ, Rows g (B^n) (C*q^n)) (p : Rows g (B-A) e) (n : ℕ) :
    Rows g (B^(n+1)-A^(n+1)) ((n+1:ℝ)*C^2*e*q^n) := by
  have id := split A (B-A) n
  rw [add_sub_cancel,eq_comm,add_comm,← eq_sub_iff_add_eq] at id
  rw [← id]
  have count : (n+1:ℝ)*C^2*e*q^n = ∑ _i ∈ range (n+1), C^2*e*q^n := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [count]
  apply assemble
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  refine mono (product (product (h i) p he) (k (n-i)) (by positivity)) ?_
  exact le_of_eq (by
    calc
      _ = C^2*e*q^(i+(n-i)) := by rw [pow_add]; ring
      _ = _ := by rw [Nat.add_sub_of_le hi'])

end
end YMCS.PowerRows
