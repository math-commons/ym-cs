import RankThree
/-! A backward inequality for integer powers. Bernoulli applied in both directions controls the loss by the squared deviation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

namespace LimitRank
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {m d : ℕ} {W : ℕ → ℝ}

lemma reverse_atom (a : 0 ≤ x) (b : 1/3 ≤ x^m) :
    7*x^m - 3*(x^m)^2 - 4 ≤ (m:ℝ)*(x-1) := by
  by_cases h : x = 0
  · subst x
    cases m with
    | zero => norm_num
    | succ m => simp at b; linarith
  have p := lt_of_le_of_ne a (Ne.symm h)
  have q : 1-x ≤ x⁻¹-1 := by
    rw [le_sub_iff_add_le,← one_div,le_div_iff₀ p]
    linarith [sq_nonneg (x-1)]
  have v := (add_le_add_right (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg m)) 1).trans
    (one_add_mul_sub_le_pow (show -1 ≤ x⁻¹ by linarith [inv_pos.mpr p]) m)
  rw [inv_pow,← one_div,le_div_iff₀ (pow_pos p _)] at v
  apply le_of_mul_le_mul_right _ (pow_pos p m)
  linarith only [v,mul_nonneg (by linarith : 0 ≤ 3*x^m-1) (sq_nonneg (x^m-1))]

lemma reverse_total (hw : ∀ i, 0 ≤ W i) (h : ∀ i < d, 1/3 ≤ W i ^ m) :
    let A := ∑ i ∈ range d, W i
    let B := ∑ i ∈ range d, W i ^ m
    let D := ∑ i ∈ range d, (W i ^ m)^2
    7*B - 3*D - 4*d ≤ (m:ℝ)*(A-d) ∧ (m:ℝ)*(A-d) ≤ B-d := by
  have a := sum_le_sum (s := range d) fun i hi =>
    reverse_atom (hw i) (h i (mem_range.mp hi))
  have b := sum_le_sum (s := range d) fun i _ =>
    one_add_mul_sub_le_pow (show -1 ≤ W i by linarith [hw i]) m
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    mul_one] at a b
  dsimp only
  exact ⟨by linarith only [a],by linarith only [b]⟩

theorem reverse_head (hw : ∀ i, 0 ≤ W i) (h : ∀ i < d, 1/3 ≤ W i ^ m)
    (q : 32 ≤ m)
    (a : |(∑ i ∈ range d, W i ^ m) - (d:ℝ)| ≤ ε)
    (b : |(∑ i ∈ range d, (W i ^ m)^2) - (d:ℝ)| ≤ ε) :
    |(∑ i ∈ range d, W i) - (d:ℝ)| ≤ ε/2 := by
  obtain ⟨i,j⟩ := reverse_total hw h
  have c : (32:ℝ) ≤ m := by exact_mod_cast q
  have e := (abs_nonneg _).trans a
  have l := mul_le_mul_of_nonneg_right c e
  rw [abs_le] at a b ⊢
  constructor <;> apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < m) <;>
    linarith only [a,b,i,j,l,e]

end LimitRank

end Exterior
end YMCS.Five
end
