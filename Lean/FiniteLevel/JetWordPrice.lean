import Majorant
import Mathlib.Analysis.Real.Sqrt

/-!
# A finite-order weight for the entire exponential word

Charge the lesser of total order and threshold just once per word.
After its first power the enhancement costs at most exp(q²/8),
uniformly in the threshold. The remaining Gaussian margin pays
for the sum over every word length.
-/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace YMCS.Curvature.WordBound

def loss (d : ℕ) : ℝ := √(max 1 (d:ℝ))

lemma loss_one (d : ℕ) : 1 ≤ loss d := by
  unfold loss
  exact Real.one_le_sqrt.mpr (le_max_left _ _)

lemma loss_sq (d : ℕ) : (d:ℝ) ≤ loss d ^ 2 := by
  rw [loss,Real.sq_sqrt (by positivity)]
  exact le_max_right _ _

lemma absorb {d j : ℕ} {u q z : ℝ} (hj : j ≤ d)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hz : 4*loss d*u ≤ z) :
    (u*q)^j ≤ z^j * exp (q^2/8) := by
  have a := zero_lt_one.trans_le (loss_one d)
  have z0 : 0 ≤ z := le_trans (by positivity) hz
  let x := q/(4*loss d)
  have one : u*q ≤ z * exp (x^2) := by
    have ex : x ≤ exp (x^2) := by nlinarith [add_one_le_exp (x^2),sq_nonneg (x-1)]
    have n : 0 ≤ x := by unfold x; positivity
    calc
      _ = 4*loss d*u*x := by unfold x; field_simp
      _ ≤ _ := mul_le_mul hz ex n z0
  refine (pow_le_pow_left₀ (by positivity) one j).trans ?_
  rw [mul_pow,← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have h := (show (j:ℝ) ≤ d by exact_mod_cast hj).trans (loss_sq d)
  unfold x
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg q)]

lemma cap {u z q r : ℝ} {p n d : ℕ} (hd : 1 ≤ d) (hn : n+1 ≤ p)
    (hu : 0 ≤ u) (hz : 4*loss d*u ≤ z) (z1 : z ≤ 1) (hq : 1 ≤ q)
    (hr : 0 ≤ r) (small : r*q ≤ z) {b : ℝ} (scale : b*r = u) :
    b^min d p * (r*q)^p ≤ u * q * exp (q^2/8) * z^n := by
  have q0 := zero_le_one.trans hq
  have z0 := (mul_nonneg hr q0).trans small
  have a : 1 ≤ min d p := by omega
  have t : p = min d p + (p - min d p) := by omega
  calc
    _ = (u*q)^(min d p) * (r*q)^(p-min d p) := by
      rw [← scale,mul_assoc b,mul_pow b,mul_assoc,← pow_add,← t]
    _ ≤ u*q*(z^(min d p-1) * exp (q^2/8))*z^(p-min d p) := by
      conv_lhs => rw [show (u*q)^(min d p) = u*q*(u*q)^(min d p-1) by
        rw [← pow_succ',Nat.sub_add_cancel a]]
      have h := absorb (j:=min d p-1) (by omega) hu q0 hz
      gcongr
    _ = u*q*exp (q^2/8)*z^(p-1) := by
      rw [show p-1 = (min d p-1)+(p-min d p) by omega,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z0 z1 (by omega)) (by positivity)

def tariff (u z q : ℝ) (n : ℕ) :=
  u * q^3 * exp (q^2/8) * (z*q^2)^n / ((n+1).factorial : ℝ)

lemma total {u z C q : ℝ} (uc : 0 ≤ u) (zc : 0 ≤ z) (c : 0 ≤ C)
    (q1 : 1 ≤ q) (zmax : C*z ≤ 1/8) (m : ℕ) :
    (∑ n ∈ range m, (n+1 : ℝ) * C^(n+1) * tariff u z q n) ≤
      C*u * (q^6*exp (q^2/4)) := by
  have h := zero_le_one.trans q1
  have e : ∀ n : ℕ, (n+1 : ℝ) * C^(n+1) * tariff u z q n =
      C*u*q^3*exp (q^2/8) * ((C*z*q^2)^n/n.factorial) := by
    intro n
    rw [tariff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ C,mul_pow,mul_pow]
    field_simp
    ring
  simp_rw [e,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (by positivity) m) (by positivity)).trans ?_
  rw [mul_assoc _ (exp _), ← exp_add,← mul_assoc (C*u)]
  have e' : q^2/8 + C*z*q^2 ≤ q^2/4 := by
    linarith [mul_le_mul_of_nonneg_right zmax (sq_nonneg q)]
  gcongr
  norm_num

end YMCS.Curvature.WordBound
end
