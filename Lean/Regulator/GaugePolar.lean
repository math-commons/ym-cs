import ForwardMean
import QuaternionFrame
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

def pair : Block →ₗ[ℝ] ℂ × ℂ where
  toFun m := (m 0 0, m 0 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pair_left (z : ℂ × ℂ) : pair (pairQ z) = z := rfl

/-- The radial decomposition uses the operator norm itself. -/
theorem polar (z : ℂ × ℂ) (w : z ≠ 0) :
    ∃ g : SU, pairQ z = ‖pairQ z‖ • g.val := by
  let a := Prediction.size (pairQ z)
  let g : SU := ⟨_,pair_normalize (pair_form z) (pair_pos w)⟩
  have p : 0 < a := Real.sqrt_pos.mpr (pair_pos w)
  have e : pairQ z = a • g.val := by
    rw [← Complex.coe_smul]
    exact (smul_inv_smul₀ (by exact_mod_cast p.ne' : (a:ℂ) ≠ 0) _).symm
  have m : ‖pairQ z‖ = a := by
    rw [e,norm_smul,compact_unit,mul_one,Real.norm_eq_abs,abs_of_pos p]
  exact ⟨g,by rw [m,e]⟩

theorem normalize {x : Block} (a : pairQ (pair x) = x) (h : 0 < ‖x‖) :
    ∃ g : SU, x = ‖x‖ • g.val := by
  have w : pair x ≠ 0 := by
    intro b
    rw [b,map_zero] at a
    exact (norm_pos_iff.mp h) a.symm
  simpa only [a] using polar (pair x) w

lemma normalize_bound {x y : Block} {u v : SU}
    (a : x = ‖x‖ • u.val) (b : y = ‖y‖ • v.val) :
    ‖x‖ * op.d u v ≤ 2 * ‖x-y‖ := by
  have d : ‖‖y‖ • v.val - ‖x‖ • v.val‖ ≤ ‖x-y‖ := by
    rw [← sub_smul,norm_smul,compact_unit,mul_one,Real.norm_eq_abs,abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  change ‖x‖ * ‖u.val-v.val‖ ≤ _
  rw [← Real.norm_of_nonneg (norm_nonneg x),← norm_smul,smul_sub,← a]
  rw [← b] at d
  linarith only [d,norm_sub_le_norm_sub_add_norm_sub x y (‖x‖ • v.val)]

end
end YMCS.Torus.GaugeCover
