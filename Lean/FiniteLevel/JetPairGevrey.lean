import JetPairSeries

/-!
# Factorial control in inverse coupling

At order 2n in the high parameter the bound grows only like a constant
to the n times n factorial. The estimate is uniform in n and allows
a truncation order proportional to the running inverse coupling.
-/
set_option autoImplicit false
noncomputable section
open Real Finset
namespace YMCS.Curvature.Jet

variable {δ t : ℝ}

lemma even_cost (n : ℕ) :
    (coefficient (2*n) / δ * t)^(2*n) =
      ((2*n:ℝ)*(8192/δ*t)^2)^n := by
  by_cases h : n = 0
  · simp [h]
  have h1 : (1:ℝ) ≤ 2*n := by exact_mod_cast (show 1 ≤ 2*n by omega)
  rw [pow_mul]
  congr 1
  unfold coefficient WordBound.loss
  rw [Nat.cast_mul,Nat.cast_ofNat,max_eq_right h1,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem factorial_cost (n : ℕ) :
    (coefficient (2*n) / δ * t)^(2*n) ≤
      (n.factorial : ℝ) * (2*exp 1*(8192/δ*t)^2)^n := by
  have h := pow_div_factorial_le_exp (n:ℝ) (by positivity) n
  rw [div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))] at h
  have f : (n:ℝ)^n ≤ exp 1 ^ n * n.factorial := by
    rwa [← exp_nat_mul,mul_one]
  rw [even_cost]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left f
    (show 0 ≤ (2*(8192/δ*t)^2)^n by positivity)).trans_eq ?_)
  · rw [← mul_pow]
    ring
  · rw [← mul_assoc,← mul_pow]
    ring

def depth (δ t : ℝ) := 1/(8*(8192/δ*t)^2)

def terms (δ t : ℝ) := 2*⌊depth δ t⌋₊

lemma at_depth (hd : 0 < δ) (ht : 0 < t) :
    (coefficient (terms δ t) / δ * t)^(terms δ t) ≤ exp (1-depth δ t) := by
  have p : 0 < depth δ t := by unfold depth; positivity
  let n := ⌊depth δ t⌋₊
  have u : (n:ℝ) ≤ depth δ t := Nat.floor_le p.le
  have h : (2*n:ℝ) * (8192/δ*t)^2 ≤ (exp 1)⁻¹ := by
    have b := (le_div_iff₀ (by positivity : 0 < 8*(8192/δ*t)^2)).mp u
    apply le_trans (b:=(4:ℝ)⁻¹)
    · linarith
    exact inv_anti₀ (exp_pos 1) (by linarith [exp_one_lt_d9])
  rw [terms,even_cost]
  refine (pow_le_pow_left₀ (by positivity) h n).trans ?_
  rw [inv_pow,← exp_nat_mul,← exp_neg,exp_le_exp]
  have k : depth δ t < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

lemma depth_eq {β : ℝ} (hd : 0 < δ) (ht : 0 < t) (h : β*t^2 = 1) :
    depth δ t = δ^2/(8*8192^2)*β := by
  rw [depth]
  field_simp
  linear_combination -h

#print axioms factorial_cost
#print axioms at_depth
#print axioms depth_eq
end YMCS.Curvature.Jet
end
