import ModerateOrders

/-!
# A quadratic extension estimate for individual nonnegative heat weights
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Variation
open Torus Torus.ShortTrace
open LimitRank
variable {r m n j d : ℕ} {A B D E z x y u t s L ε δ μ : ℝ}
variable {W : ℕ → ℝ} {F : Box} {S : Spectrum F}

lemma safe_power (p : 0 ≤ x) (a : m*(x-1) ≤ 1/2) : x^m ≤ 2 := by
  by_cases h : x ≤ 1
  · exact (pow_le_one₀ p h).trans (by norm_num)
  have v : 0 ≤ x-1 := by linarith
  suffices y : x^m ≤ 1 + 2*m*(x-1) by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast at a ⊢
    have i := ih (by linarith)
    rw [pow_succ]
    linarith only [i,mul_le_mul_of_nonneg_right
      (show x^m ≤ 2 by linarith only [i,a,v]) v]

lemma first_change (p : 0 ≤ x) (a : m*(x-1) ≤ 1/2) :
    |x^m - 1| ≤ 2*m*|x-1| := by
  have z (n : ℕ) (b : n ≤ m) : x^n ≤ 2 := by
    by_cases h : x ≤ 1
    · exact (pow_le_one₀ p h).trans (by norm_num)
    exact (pow_le_pow_right₀ (le_of_not_ge h) b).trans (safe_power p a)
  suffices ∀ i, i ≤ m → |x^i-1| ≤ 2*(i:ℝ)*|x-1| from this m le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro e
    have b := Nat.le_of_succ_le e
    rw [show x^(i+1)-1=x^i-1+x^i*(x-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (pow_nonneg p i),Nat.cast_succ]
    linarith only [ih b,mul_le_mul_of_nonneg_right (z i b) (abs_nonneg (x-1))]

lemma curvature (p : 0 ≤ x) (a : m*(x-1) ≤ 1/2) :
    |x^m - (1+m*(x-1))| ≤ (m:ℝ)^2*(x-1)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have b : m*(x-1) ≤ 1/2 := by
      push_cast at a
      by_cases h : x ≤ 1
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans (by norm_num)
      linarith
    push_cast
    rw [show x^(m+1) - (1+((m:ℝ)+1)*(x-1)) =
      (x^m - (1+m*(x-1)))+(x^m-1)*(x-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have e := mul_le_mul_of_nonneg_right (first_change p b) (abs_nonneg (x-1))
    rw [mul_assoc,← sq,sq_abs] at e
    linarith only [ih b,e,sq_nonneg (x-1)]

#print axioms safe_power
#print axioms first_change
#print axioms curvature

end YMCS.Five.Exterior.Variation
