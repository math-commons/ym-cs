import PeakShiftPrice
import PeakShiftIdentity
/-!
# The based plaquette operator and the shift of its arguments
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
variable {w : I → E} {l : ℝ}
variable {δ z X Y Z : ℝ}
def face (h : ℝ) (S T : E ≃ₗᵢ[ℝ] E) (x : E) :=
  comm h S T (S.symm (T.symm x))

lemma face_eq (h : ℝ) (S T : E ≃ₗᵢ[ℝ] E) (x : E) :
    face h S T x = (h⁻¹)^2 • (S (T (S.symm (T.symm x))) - x) := by
  simp only [face,comm,LinearIsometryEquiv.apply_symm_apply]

lemma Curved.face_le (f : Curved h S T c) (x : E) : ‖face h S T x‖ ≤ c*‖x‖ := by
  unfold face
  simpa only [LinearIsometryEquiv.norm_map] using f (S.symm (T.symm x))

lemma Curved.face_sub (f : Curved h S T c) (x y : E) :
    ‖face h S T x - face h S T y‖ ≤ c * ‖x-y‖ := by
  have e : face h S T (x-y) = face h S T x - face h S T y := by
    simp only [face_eq,map_sub]
    module
  rw [← e]
  exact f.face_le _

lemma increment (hh : 0 < h) (S : E ≃ₗᵢ[ℝ] E) (x : E) :
    ‖S x-x‖ = h*‖D h S x‖ := by
  rw [D,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < h⁻¹),mul_inv_cancel_left₀ hh.ne']

lemma around (hh : 0 < h) (S T : E ≃ₗᵢ[ℝ] E) (y : E) :
    ‖T (S (T.symm y))-y‖ ≤ h*(‖D h S y‖ + 2*‖D h T y‖) := by
  have z₀ : ‖T.symm y - y‖ = h*‖D h T y‖ := by
    rw [← T.norm_map, map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev,increment hh]
  have z₁ := norm_sub_le_norm_sub_add_norm_sub (S (T.symm y)) (S y) y
  rw [← map_sub S,LinearIsometryEquiv.norm_map,z₀,increment hh] at z₁
  have z₂ := norm_sub_le_norm_sub_add_norm_sub (T (S (T.symm y))) (T y) y
  rw [← map_sub T,LinearIsometryEquiv.norm_map,increment hh] at z₂
  linarith only [z₁,z₂]

#print axioms face_eq
#print axioms Curved.face_sub
#print axioms around

end YMCS.Peak.Shift
