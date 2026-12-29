import SmallGauge
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}
open Cells LatticePaths Prediction
variable (P : Grid M h) (U : Field M) {a b : Box}

open Real

lemma resolution (p : 0 < t) (w : t ≤ 1) :
    ∃ h : ℕ, 0 < h ∧ (h:ℝ)*t ≤ 1 ∧ 1 ≤ 2*h*t := by
  let h := ⌊1/t⌋₊
  have q : 0 < h := Nat.floor_pos.mpr ((le_div_iff₀ p).mpr (by simpa))
  have a : (h:ℝ) ≤ 1/t := Nat.floor_le (by positivity)
  have b : 1/t < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have i : (1:ℝ) ≤ h := by exact_mod_cast q
  exact ⟨h,q,(le_div_iff₀ p).mp a,(div_le_iff₀ p).mp (by linarith)⟩

lemma fit_period (p : 0 < (n:ℝ)) (a : 8/(n:ℝ) ≤ t) (b : (h:ℝ)*t ≤ 1) :
    8*h ≤ n := by
  have q := (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) h)).trans b
  rw [← mul_div_assoc,div_le_iff₀ p] at q
  exact_mod_cast (by linarith only [q] : (8:ℝ)*h ≤ n)

lemma fit_flat (p : 0 < s) (y : s ≤ 1) (e : s ≤ ε)
    (a : √u/s ≤ t) (b : (h:ℝ)*t ≤ 1) (d : 0 ≤ u) :
    (h:ℝ)^2 * √(2*(u^2/2)) ≤ ε := by
  have q := (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) h)).trans b
  rw [← mul_div_assoc,div_le_iff₀ p,one_mul] at q
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.sqrt_sq d]
  have g := pow_le_pow_left₀ (by positivity) q 2
  rw [mul_pow,Real.sq_sqrt d] at g
  exact g.trans (by nlinarith only [mul_le_mul_of_nonneg_left y p.le,e])

lemma any_frame (a : 2 < t) : SmallFrames t r M := by
  intro V _
  refine ⟨1,fun i => ?_⟩
  have b (u v : SU) : op.d u v ≤ 2 := by
    change ‖u.val-v.val‖ ≤ _
    simpa only [compact_unit,one_add_one_eq_two] using norm_sub_le u.val v.val
  exact (b _ _).trans_lt a

end
end YMCS.Torus.GaugeCover
