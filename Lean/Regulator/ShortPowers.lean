import MassRead
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

/-- Newton expansion at one. It needs only the moments at the integers
between q and q+2k, even though the target moment is q+3k. -/
def delta (f : ℕ → ℝ) (q i : ℕ) :=
  ∑ j ∈ range (i+1), f (q+j) * (-1)^(i-j) * (i.choose j:ℝ)

def truncate (f : ℕ → ℝ) (q k : ℕ) :=
  ∑ i ∈ range (3*k+1), if i ≤ 2*k then delta f q i * ((3*k).choose i:ℝ) else 0

lemma point (x : ℝ) (q i : ℕ) :
    delta (fun n => x^n) q i = x^q * (x-1)^i := by
  rw [sub_eq_add_neg,add_pow,mul_sum]
  unfold delta
  exact sum_congr rfl fun j _ => by simp only [pow_add,mul_assoc]

lemma complete (x : ℝ) (q k : ℕ) :
    x^(q+3*k) =
      ∑ i ∈ range (3*k+1), delta (fun n => x^n) q i * ((3*k).choose i:ℝ) := by
  rw [pow_add]
  conv_lhs => rhs; lhs; rw [show x = (x-1)+1 by ring]
  rw [add_pow,mul_sum]
  simp only [one_pow,mul_one,point,mul_assoc]

lemma term (h : 0 ≤ x) (b : x ≤ 1) (a : u+2*k ≤ q) (w : 2*k ≤ i) :
    |delta (fun n => x^n) q i| ≤ x^u * (1/4)^(2*k) := by
  rw [point,abs_mul,abs_pow,abs_of_nonneg h,abs_pow,
    abs_of_nonpos (sub_nonpos.mpr b),neg_sub]
  have g := sub_nonneg.mpr b
  refine (mul_le_mul (pow_le_pow_of_le_one h b a)
    (pow_le_pow_of_le_one g (show 1-x ≤ 1 by linarith) w)
    (by positivity) (by positivity)).trans ?_
  rw [pow_add,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show x*(1-x) ≤ 1/4 by nlinarith [sq_nonneg (2*x-1)]) _) (by positivity)

end
end YMCS.Torus.ShortTrace
