import RayConstancy
import DeficitRows
/-!
# An explicit mesh threshold for lattice count pinning
At fixed rank the schedule eventually has at least this many sites per R.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace ConvexMesh
variable {F : Logs} {r L : ℕ} {p q ε : ℝ}

def fine (r : ℕ) : ℝ := 28*((r:ℝ)+1)^8

lemma small_product (s : 1024*ε ≤ tolerance r) :
    512*ε * ((r:ℝ)+1)^7 ≤ 1 := by
  have z : 1 ≤ (r:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have u : 512*ε ≤ tolerance r := by linarith only [s,tol_pos r]
  have w : ((r:ℝ)+1)^7 ≤ 2^120 * ((r:ℝ)+1)^9 := by
    exact (pow_le_pow_right₀ z (by decide : 7 ≤ 9)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  exact (mul_le_mul_of_nonneg_right u (by positivity)).trans
    ((mul_le_mul_of_nonneg_left w (tol_pos r).le).trans
      (div_mul_cancel₀ 1 (by positivity)).le)

lemma offset_exp (h : exp (offset F) ≤ (r:ℝ)+1/8) (a : p ≤ 7*offset F) :
    exp p ≤ ((r:ℝ)+1)^7 ∧ p ≤ 7*((r:ℝ)+1) := by
  have w : exp (offset F) ≤ (r:ℝ)+1 := by linarith only [h]
  have v := pow_le_pow_left₀ (exp_pos _).le w 7
  have t : exp (7*offset F) = exp (offset F)^7 := by
    simpa using exp_nat_mul (offset F) 7
  exact ⟨(exp_le_exp.mpr a).trans (t.le.trans v),
    by linarith only [a,w,add_one_le_exp (offset F)]⟩

theorem pin_two (h : exp (offset F) ≤ (r:ℝ)+1/8)
    (u : 0 < L) (z : fine r ≤ L) (e : 0 ≤ ε) (s : 1024*ε ≤ tolerance r)
    (a : 0 ≤ p ∧ p ≤ 7*offset F) (b : 0 ≤ q ∧ q ≤ 7*offset F)
    (c : Rounds p q L ε) : |p-q| ≤ 100*ε := by
  obtain ⟨v,P⟩ := offset_exp h a.2
  obtain ⟨w,Q⟩ := offset_exp h b.2
  apply c.ends v w u e (small_product s) (one_le_pow₀ (by simp))
  have d : |q-p| ≤ 7*((r:ℝ)+1) := abs_le.mpr
    ⟨by linarith only [a,b,P],by linarith only [a,b,Q]⟩
  refine le_trans (b:=fine r) ?_ z
  unfold fine
  calc
    _ ≤ 4*(7*((r:ℝ)+1)) * ((r:ℝ)+1)^7 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num)) (by positivity)
    _ = _ := by ring

end ConvexMesh

#print axioms ConvexMesh.small_product
#print axioms ConvexMesh.offset_exp
#print axioms ConvexMesh.pin_two

end FiveBox
end YMCS.Marked.FiniteLevel
