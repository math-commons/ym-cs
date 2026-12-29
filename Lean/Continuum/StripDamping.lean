import StripAbove
/-! A strictly positive damping time makes the second energy moment automatic. The remaining lower bound involves that same damping time. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {A : ℕ × ℕ → ℝ} {E : ℕ → ℝ} {α τ : ℝ}

def testValue (A : ℕ × ℕ → ℝ) (E : ℕ → ℝ) (τ : ℝ) :=
  ∑' i, first (frozen A E τ) E i

lemma exp_first (p : 0 < τ) (x : ℝ) : exp (-τ*x)*x ≤ 1/τ := by
  rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_div_iff₀ (exp_pos _) p]
  linarith only [add_one_le_exp (τ*x)]

lemma exp_second (p : 0 < τ) (e : 0 ≤ x) : exp (-τ*x)*x^2 ≤ 2/τ^2 := by
  rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_div_iff₀ (exp_pos _) (pow_pos p 2)]
  linarith only [quadratic_le_exp_of_nonneg (mul_nonneg p.le e),mul_nonneg p.le e]

lemma test_series (a : ∀ i, 0 ≤ A i) (e : ∀ i, 0 ≤ E i)
    (p : 0 < τ) (u : Summable A) :
    Summable (first (frozen A E τ) E) := by
  have g (i : ℕ × ℕ) : first (frozen A E τ) E i ≤ A i*(1/τ) := by
    rw [first,frozen,mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_first p (E i.2)) (a i)
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (mul_nonneg (a i) (exp_pos _).le) (e _)) g (u.mul_right _)

theorem damped_moment (a : ∀ i, 0 ≤ A i) (e : ∀ i, 0 ≤ E i)
    (p : 0 < τ) (u : Summable A) (k : ∑' i, A i ≤ C) (q : α ≤ testValue A E τ) :
    Moment A E α (C*(2/τ^2)) := by
  have i (j : ℕ × ℕ) : 0 ≤ frozen A E τ j := mul_nonneg (a j) (exp_pos _).le
  have h (j : ℕ × ℕ) : frozen A E τ j ≤ A j :=
    mul_le_of_le_one_right (a _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.le) (e _)))
  have v (j : ℕ × ℕ) : second (frozen A E τ) E j ≤ A j * (2/τ^2) := by
    rw [second,frozen,mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_second p (e _)) (a _)
  have l := Summable.of_nonneg_of_le (fun j => mul_nonneg (i j) (sq_nonneg _)) v (u.mul_right _)
  refine ⟨_,_,_,i,h,(test_series a e p u).hasSum,l.hasSum,q,?_⟩
  exact (hasSum_le v l.hasSum (u.hasSum.mul_right _)).trans
    (mul_le_mul_of_nonneg_right k (by positivity))

lemma test_lower (a : ∀ i, 0 ≤ A i) (e : ∀ i, 0 ≤ E i)
    (p : 0 < τ) (u : Summable A) :
    (∑' i, frozen A E τ i) - (∑' i, frozen A E (2*τ) i) ≤ τ * testValue A E τ := by
  refine hasSum_le ?_ ((frozen_series a u e p.le).hasSum.sub
    (frozen_series a u e (by positivity : 0 ≤ 2*τ)).hasSum)
    ((test_series a e p u).hasSum.mul_left τ)
  intro i
  simp only [first,frozen]
  rw [show -(2*τ)*E i.2 = -τ*E i.2 + -τ*E i.2 by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-τ*E i.2))
    (mul_nonneg (a i) (exp_pos (-τ*E i.2)).le)]

end Strip

end Exterior
end YMCS.Five
end
