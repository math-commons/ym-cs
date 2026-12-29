import ProbeChoice
import TerminalTargets
import MeshRound
/-!
# Returning from power sums to the signed five-box logarithms
An arbitrary common volume slope is allowed.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

variable {r d : ℕ} {a : ℝ} {F : Logs}

def target (a : ℝ) (d : ℕ) : Logs := fun s => a * vol s + log d

lemma linear_target (a : ℝ) (d : ℕ) :
    offset (target a d) = log d ∧ ∀ s, errorAt (target a d) s = 0 := by
  have z : bulk (target a d) = a := by
    norm_num [bulk,target,big,little,vol]
    ring
  have y : offset (target a d) = log d := by
    rw [offset,z]
    norm_num [target,little,vol]
  refine ⟨y,fun s => ?_⟩
  rw [errorAt,z,y,target]
  ring

lemma power_close (v : 0 < d)
    (h : ∀ s, Boxes s → |exp (F s-a*vol s)-d| ≤ tolerance r / 256) :
    Close F (target a d) (tolerance r/128) := by
  intro s w
  have t : 1 ≤ (d:ℝ) := by exact_mod_cast v
  have b := (h s w).trans (le_mul_of_one_le_right
    (div_nonneg (tol_pos r).le (by norm_num)) t)
  have k := Five.log_ratio (exp_pos _) (Nat.cast_pos.mpr v) b
    (by linarith only [tol_small r])
  rw [log_exp,abs_sub_comm] at k
  rw [target,← sub_sub]
  linarith only [k]

lemma tol_mul (z : d ≤ r) : tolerance r * d ≤ 1 := by
  have t : (d:ℝ) ≤ r := by exact_mod_cast z
  have u : 1 ≤ (r:ℝ)+1 := by simp
  have v : (d:ℝ) ≤ 2^120*((r:ℝ)+1)^9 :=
    (t.trans (le_add_of_nonneg_right zero_le_one)).trans
      ((le_self_pow₀ u (by decide)).trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num))))
  unfold tolerance
  rwa [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]

theorem fit_from_power (v : 0 < d) (z : d ≤ r)
    (h : ∀ s, Boxes s → |exp (F s-a*vol s)-d| ≤ tolerance r / 256) :
    Fit F r := by
  have p := power_close v h
  have u := offset_close p
  rw [(linear_target a d).1] at u
  refine of_cells ?_ ?_
  · have w := (comparison (e:=tolerance r/64) (by have := tol_pos r; positivity)
      (by linarith only [tol_small r])
      (by linarith only [(abs_le.mp u).1,tol_pos r] : -(7:ℝ)*(tolerance r/64) ≤ offset F-log d)
      (by linarith only [(abs_le.mp u).2])).2
    have g := mul_le_mul_of_nonneg_right w (exp_pos (log d)).le
    rw [← exp_add,sub_add_cancel,exp_log (Nat.cast_pos.mpr v)] at g
    linarith only [g,tol_mul z,show (d:ℝ) ≤ r by exact_mod_cast z]
  intro s b
  have c := residual_close p b
  rw [(linear_target a d).2,mul_zero,sub_zero] at c
  rw [cell_cancel]
  linarith only [c,tol_pos r]

end SingleCut

#print axioms SingleCut.linear_target
#print axioms SingleCut.power_close
#print axioms SingleCut.tol_mul
#print axioms SingleCut.fit_from_power

end FiveBox
end YMCS.Marked.FiniteLevel
