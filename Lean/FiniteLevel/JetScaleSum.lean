import JetWordPrice
/-!
# A uniform sum over scales on either side of fusion

At the step into a grid of spacing a put x = d/a. The ratios between
successive spacings may vary. There is no dependence on the number
of steps, the finest spacing or where x crosses one.
-/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace YMCS.Curvature.Scales

def primitive (x : ℝ) := x / (1+x)

def price (c : ℝ) (n : ℕ) := (n.factorial : ℝ) / c^n

def reserve (c : ℝ) (n : ℕ) :=
  2 * price c n + 3 * price c (n+1) + price c (n+2)

variable {c x y : ℝ}

lemma reserve_nonneg (hc : 0 < c) (n : ℕ) : 0 ≤ reserve c n := by
  unfold reserve price
  positivity

lemma monomial (hc : 0 < c) (hx : 0 ≤ x) (n : ℕ) :
    x^n * exp (-(c*x)) ≤ price c n := by
  have v := pow_div_factorial_le_exp (c*x) (by positivity) n
  rw [mul_pow] at v
  rw [exp_neg,price]
  field_simp at v ⊢
  linarith

lemma interval (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2*y ≤ x) :
    x / ((1+x)*(2+x)) ≤ primitive x - primitive y := by
  have t : primitive y ≤ primitive (x/2) := by
    unfold primitive
    field_simp
    linarith
  refine le_trans (le_of_eq ?_) (sub_le_sub_left t (primitive x))
  unfold primitive
  field_simp
  ring

lemma step (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2*y ≤ x) (n : ℕ) :
    x^(n+1) * exp (-(c*x)) ≤ reserve c n * (primitive x - primitive y) := by
  have a : x^n * exp (-(c*x)) * ((1+x)*(2+x)) ≤ reserve c n := by
    unfold reserve
    have l := monomial hc hx n
    have m := monomial hc hx (n+1)
    have r := monomial hc hx (n+2)
    rw [pow_succ] at m
    rw [pow_add] at r
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (interval hx hy h) (reserve_nonneg hc n))
  have r := mul_le_mul_of_nonneg_right a (show 0 ≤ x / ((1+x)*(2+x)) by positivity)
  refine le_trans (le_of_eq ?_) r
  rw [mul_assoc (x^n * _),mul_div_cancel₀ _ (by positivity),pow_succ]
  ring

/-- A finite descending history. The final entry may be zero. -/
structure Cascade (J : ℕ) (x : ℕ → ℝ) : Prop where
  nn : ∀ i ≤ J, 0 ≤ x i
  gap : ∀ i < J, 2*x (i+1) ≤ x i

theorem sum_scales {J : ℕ} {r : ℕ → ℝ} (h : Cascade J r) (hc : 0 < c) (n : ℕ) :
    (∑ i ∈ range J, r i ^ (n+1) * exp (-(c*r i))) ≤ reserve c n := by
  refine (sum_le_sum (s:=range J) fun i hi =>
    step hc (h.nn i (mem_range.mp hi).le) (h.nn (i+1) (mem_range.mp hi))
      (h.gap i (mem_range.mp hi)) n).trans ?_
  rw [← mul_sum,sum_range_sub' (fun i => primitive (r i))]
  apply mul_le_of_le_one_right (reserve_nonneg hc n)
  have p := h.nn 0 (Nat.zero_le _)
  have q := h.nn J le_rfl
  unfold primitive
  exact (sub_le_self _ (by positivity)).trans ((div_le_one (by positivity)).mpr (by linarith))

#print axioms sum_scales
end YMCS.Curvature.Scales
end
