import LevelHead
/-!
# A common volume term and two measured regular amplitudes suffice for the count
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


variable {G : Logs} {a : ℂ}

theorem center (p : Head G k a little) (q : Head G k a big) (hk : 0 < k) :
    |offset G - log (k:ℝ)| ≤ 9/56 := by
  have x := abs_le.mp (p.offset hk)
  have y := abs_le.mp (q.offset hk)
  rw [show vol little = 1 by norm_num [vol,little]] at x
  rw [show vol big = 8 by norm_num [vol,big]] at y
  unfold offset bulk
  rw [abs_le]
  constructor <;> linarith only [x.1,x.2,y.1,y.2]

theorem count (p : Head G k a little) (q : Head G k a big) (hk : 0 < k) :
    exp (offset G) ≤ 3/4 * ((2*k:ℕ):ℝ) := by
  have v : 0 < (k:ℝ) := by exact_mod_cast hk
  have a := (abs_le.mp (center p q hk)).2
  have t := add_one_le_exp (log k - offset G)
  rw [exp_sub,exp_log v] at t
  have i := (le_div_iff₀ (exp_pos _)).mp t
  have j := mul_le_mul_of_nonneg_right (show (2:ℝ)/3 ≤ log k - offset G + 1 by
    linarith only [a]) (exp_pos (offset G)).le
  push_cast
  linarith only [j,i]

theorem lower (p : Head G k a little) (q : Head G k a big) (hk : 0 < k) :
    (k:ℝ)*47/56 ≤ exp (offset G) := by
  have v : 0 < (k:ℝ) := by exact_mod_cast hk
  have a := (abs_le.mp (center p q hk)).1
  have t := add_one_le_exp (offset G - log k)
  rw [exp_sub,exp_log v] at t
  have i := (le_div_iff₀ v).mp (le_trans (by linarith only [a] :
    (47:ℝ)/56 ≤ offset G-log k+1) t)
  linarith only [i]

#print axioms center
#print axioms count
#print axioms lower

end YMCS.Level
