import NewtonTail
import OneSided
import WilsonCooling
/-!
# Moment bounds in units of the top eigenvalue
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

variable {w : ℕ → ℝ} {r m : ℕ} {a ε : ℝ}

def remMass (w : ℕ → ℝ) (r : ℕ) := ∑' i, w (i+r)
def headMass (w : ℕ → ℝ) (r : ℕ) (m : ℕ) := power w (range r) m

lemma rem_nn (p : UnitList w) (r : ℕ) : 0 ≤ remMass w r := tsum_nonneg fun _ => p.nn _

lemma moment_one (p : UnitList w) (h : 0 < m) : 1 ≤ moments w m := by
  have t := (powers_sum p h).le_tsum 0 (fun i _ => pow_nonneg (p.nn i) m)
  simpa only [p.first,one_pow,moments] using t

lemma split_moment (p : UnitList w) (h : 0 < m) (r : ℕ) :
    moments w m = headMass w r m + ∑' i, w (i+r)^m :=
  ((powers_sum p h).sum_add_tsum_nat_add r).symm

lemma mass_split (p : UnitList w) (r : ℕ) : mass w ≤ r + remMass w r := by
  have q : (∑ i ∈ range r, w i) ≤ (r:ℝ) := by
    simpa using (sum_le_sum (s:=range r) (fun i _ => at_most p i))
  rw [mass,← p.sum.sum_add_tsum_nat_add r]
  exact add_le_add q le_rfl

lemma moments_upper (p : UnitList w) (h : 0 < m) : moments w m ≤ mass w :=
  (powers_sum p h).tsum_le_tsum (fun i => pow_le_of_le_one (p.nn i) (at_most p _) h.ne') p.sum

lemma trunc_error (p : UnitList w) (h : 0 < m) (l : 0 ≤ a)
    (e : remMass w r ≤ ε) :
    |a^m*moments w m - headMass (fun i => a*w i) r m| ≤ (a*ε)^m := by
  have k : headMass (fun i => a*w i) r m = a^m * headMass w r m := by
    simp [headMass,power,mul_pow,mul_sum]
  rw [k,split_moment p h r,mul_add,add_sub_cancel_left,mul_pow,
    abs_of_nonneg (mul_nonneg (pow_nonneg l m) (tsum_nonneg fun _ => pow_nonneg (p.nn _) _))]
  exact mul_le_mul_of_nonneg_left
    ((sum_power ((summable_nat_add_iff r).mpr p.sum) (fun i => p.nn (i+r)) h).trans
      (pow_le_pow_left₀ (rem_nn p r) e m)) (pow_nonneg l _)

lemma normalized_compare (p : UnitList w) (l : 0 < a) (b : 0 ≤ ε) (v : ℕ → ℝ)
    (e : ∀ m, 0 < m → m ≤ r+1 →
        |a^m * moments w m - headMass v r m| ≤ ε^m) :
    a * remMass w r ≤ 2*((r:ℝ)+1)*ε := by
  have h : remMass w r ≤ 2*((r:ℝ)+1)*(ε/a) := by
    apply compare_r p (div_nonneg b l.le) (fun i => v i/a)
    intro m y z
    have t := e m y z
    rw [abs_sub_comm] at t
    simp only [power,div_pow,← sum_div]
    rw [div_sub' (pow_pos l m).ne',abs_div,abs_of_pos (pow_pos l m)]
    exact div_le_div_of_nonneg_right t (pow_pos l m).le
  rw [← mul_div_assoc, le_div_iff₀ l] at h
  rwa [mul_comm]

#print axioms rem_nn
#print axioms moment_one
#print axioms split_moment
#print axioms mass_split
#print axioms moments_upper
#print axioms trunc_error
#print axioms normalized_compare

end FiveBox
end YMCS.Marked.FiniteLevel
