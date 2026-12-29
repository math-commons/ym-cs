import StripNewPoint
/-!
# Change back to ground units at the new point
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Strip
variable {S : Strip} {r m x s : ℕ} {ε : ℝ}

lemma gain (r : ℕ) : 8*((r:ℝ)+1)^2 * linearCost r ≤ axisCost r := by
  have x : 1 ≤ (r:ℝ)+1 := by simp
  unfold axisCost
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (linear_one _))
  linarith only [pow_le_pow_right₀ x (show 2 ≤ 3 by omega),sq_nonneg ((r:ℝ)+1)]

lemma Window.ground (a : S.Window r ε) (u : Bool)
    (b : widthAt r < 2*s) (c : s ≤ widthAt r) :
    1 ≤ 2*((r:ℝ)+1)*S.g u (2*s) := by
  have p : 0 < 2*s := by omega
  have y := S.pos u _ p
  have v := S.unit u _ p
  have m := mul_le_mul_of_nonneg_left (mass_split v r) y.le
  have h := S.anchor p
  rw [S.cut u _ _ one_pos p,pow_one,show moments (S.w u (2*s)) 1 =
    mass (S.w u (2*s)) by simp [mass,moments]] at h
  have low : 8*((r:ℝ)+1)*linearCost r ≤ axisCost r := by
    apply le_trans _ (gain r)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_self_pow₀ (by simp) (by decide)) (by norm_num))
      (zero_le_one.trans (linear_one r))
  linarith only [h,y,m,a.tail_scale u b c,
    (mul_le_mul_of_nonneg_right low a.nn).trans_lt a.small]

lemma Window.convert_bound (a : S.Window r ε) (u : Bool)
    (b : widthAt r < 2*s) (c : s ≤ widthAt r) {x : ℝ} (n : 0 ≤ x)
    (v : S.g u (2*s) * x ≤ 4*((r:ℝ)+1)*linearCost r * ε) : x ≤ axisCost r * ε := by
  have f := mul_le_mul_of_nonneg_left v (show 0 ≤ 2*((r:ℝ)+1) by positivity)
  linarith only [f,mul_le_mul_of_nonneg_right (a.ground u b c) n,
    mul_le_mul_of_nonneg_right (gain r) a.nn]

theorem Window.twice (a : S.Window r ε) (p : 0 < s) (c : s ≤ widthAt r) :
    S.Cheap r (axisCost r * ε) (2*s) := by
  intro u
  rcases le_or_gt (2*s) (widthAt r) with e|e
  · have d := a.old _ (by omega) e u
    have j := le_mul_of_one_le_left a.nn (axis_lower r)
    exact ⟨d.1.trans j,d.2.trans j⟩
  refine ⟨a.convert_bound u e c (rem_nn (S.unit u _ (by omega)) _) (a.tail_scale u e c),
    a.convert_bound u e c (S.nn ..) ?_⟩
  have m := mul_nonneg (zero_le_one.trans (linear_one r)) a.nn
  have k := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) m
  cases u
  · linarith only [a.across e c,m,k]
  linarith only [a.along e c,m,k]

end Strip

#print axioms Strip.gain
#print axioms Strip.Window.ground
#print axioms Strip.Window.convert_bound
#print axioms Strip.Window.twice

end FiveBox
end YMCS.Marked.FiniteLevel
