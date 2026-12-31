import PeriodicContraction
import ParityScalarSum
/-!
# From scale ratios to the geometric exponents in the omitted sum
-/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical Matrix
namespace YMCS.CloverTail.Spatial
open Convolution
open YMCS.Torus
open YMCS.AnalyticHistory.Powers (Face feet)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.Ward.Path (offset locate)
variable {N : Shape}

def len (l : ℕ+) (i : ℕ) : ℝ := (l.val:ℝ)^i
def rate (l : ℕ+) := (√(l.val:ℝ))⁻¹

lemma len_pos (l : ℕ+) (i : ℕ) : 0 < len l i := by unfold len; positivity
lemma len_one (l : ℕ+) (i : ℕ) : 1 ≤ len l i :=
  one_le_pow₀ (by exact_mod_cast l.property)
lemma rate_pos (l : ℕ+) : 0 < rate l := by unfold rate; positivity
lemma rate_lt {l : ℕ+} (h : 1 < l.val) : rate l < 1 := by
  apply inv_lt_one_of_one_lt₀
  simpa using Real.sqrt_lt_sqrt zero_le_one (show (1:ℝ) < l.val by exact_mod_cast h)

variable {l : ℕ+} {i j w u a b c e : ℕ}
lemma len_mono (l : ℕ+) (h : i ≤ j) : len l i ≤ len l j :=
  pow_le_pow_right₀ (by exact_mod_cast l.property) h

lemma ratio (l : ℕ+) (h : i ≤ j) :
    rate l ^ gap i j = √(len l i) / √(len l j) := by
  have hl : 0 < √(l.val:ℝ) := by positivity
  have sq (n : ℕ) : √(len l n) = √(l.val:ℝ)^n := by
    have z := Real.sqrt_sq (show 0 ≤ √(l.val:ℝ)^n by positivity)
    rw [← pow_mul,mul_comm n,pow_mul,Real.sq_sqrt (by positivity)] at z
    exact z
  rw [gap,Nat.sub_eq_zero_of_le h,zero_add,rate,inv_pow,pow_sub₀ _ hl.ne' h,
    ← div_eq_mul_inv,inv_div,sq,sq]

lemma direct_ratio (l : ℕ+) (h : i ≤ j) :
    rate l ^ (2 * gap i j) = len l i / len l j := by
  rw [mul_comm,pow_mul,ratio l h,div_pow,Real.sq_sqrt (len_pos _ _).le,
    Real.sq_sqrt (len_pos _ _).le]

lemma mutual_ratio (l : ℕ+) (h : i ≤ j) :
    rate l ^ (gap j w + gap j i) =
      if w ≤ j then √(len l w) / √(len l j) * (√(len l i) / √(len l j))
      else √(len l j) / √(len l w) * (√(len l i) / √(len l j)) := by
  rw [pow_add,gap_comm j i,ratio l h]
  split_ifs with s
  · rw [gap_comm j w,ratio l s]
  · rw [ratio l (le_of_not_ge s)]

lemma terminal_power (h : max a (max c e) = w+u) :
    u + endExponent w u a c e ≤ exponent w a c e := by
  unfold endExponent exponent
  split_ifs <;> unfold gap <;> omega

lemma geometric {D ρ W : ℝ} (p : 0 ≤ ρ) (t : ρ < 1) (n : 0 ≤ D)
    (d : |W| ≤ D * ρ^exponent w a c e) :
    |W| ≤ if max a (max c e) = w+u then
      D * ρ^u * ρ^endExponent w u a c e else D * ρ^exponent w a c e := by
  split_ifs with h
  · rw [mul_assoc,← pow_add]
    exact d.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one p t.le (terminal_power h)) n)
  · exact d

#print axioms direct_ratio
#print axioms mutual_ratio
#print axioms geometric

end YMCS.CloverTail.Spatial
end
