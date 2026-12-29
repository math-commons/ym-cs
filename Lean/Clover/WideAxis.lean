import WideResample
/-!
# An axis estimate with no loss inside the observed interval
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox Torus.ShortTrace
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}


def factor (m x : ℕ) : ℝ := if x ≤ 3*m then 1 else 8*x/m

lemma unit (hm : 0 < m) (x : ℕ) : 1 ≤ factor m x := by
  rw [factor]
  split
  · exact le_rfl
  · next e =>
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (by omega : m ≤ 8*x)

theorem axis (h : Padded Z w) (hm : 0 < m) (p : 0 < x)
    (cost : factor m x ^ 2 * ε ≤ FiveBox.tiny)
    (e : ∀ i : ℕ, 0 < i → i ≤ 3*m → |Z i-C| ≤ ε) :
    |Z x-C| ≤ factor m x ^ 2 * ε := by
  by_cases b : x ≤ 3*m
  · simpa [factor,b] using e x p b
  let n := x / m
  have q : 3 ≤ n := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have lo : n*m ≤ x := Nat.div_mul_le_self x m
  have hi : x ≤ (n+1)*m := (Nat.div_lt_iff_lt_mul hm |>.mp (lt_add_one n)).le
  have nn := (abs_nonneg _).trans (e 1 one_pos (by omega))
  have t : 6*((n:ℝ)+1) ≤ factor m x := by
    rw [factor,if_neg b,le_div_iff₀ (by positivity)]
    have y : 6*(n+1) ≤ 8*n := by omega
    have g : 6*(n+1)*m ≤ 8*x :=
      (Nat.mul_le_mul_right _ y).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ lo)
    exact_mod_cast g
  have r := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) t 2) nn
  have w := mul_nonneg (sq_nonneg ((n:ℝ)+1)) nn
  refine (extend h hm q lo hi ?_ e).trans ?_
  · unfold FiveBox.tiny at cost
    linarith only [cost,r,w]
  · linarith only [r,w]

#print axioms unit
#print axioms axis

end YMCS.Marked.FiniteLevel.WindowTest
