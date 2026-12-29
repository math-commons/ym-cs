import PeakShiftBase
/-!
# Staggered star and the exact divergence and curl identities
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
def starField (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) (i : I) := A i (v i)
def backwards (A : I → E ≃ₗᵢ[ℝ] E) (i : I) := (A i).symm

theorem star_div (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) :
    div h A (starField A v) = -(∑ i, D h (A i) (v i)) := by
  simp only [div,starField,D,LinearIsometryEquiv.symm_apply_apply,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by module

omit [Fintype I] in
theorem star_curl (hh : 0 < h) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) (i j : I) :
    curl h A (starField A v) i j + A i (A j (curl h (backwards A) v i j)) =
      h • (comm h (A i) (A j) (v i) + comm h (A i) (A j) ((A i).symm (v j))) := by
  simp only [curl,starField,D,backwards,comm,map_sub,map_smul,
    LinearIsometryEquiv.apply_symm_apply,smul_add,smul_smul]
  rw [show h * h⁻¹ ^ 2 = h⁻¹ by field_simp]
  module

omit [Fintype I] in
theorem star_control (hh : 0 < h) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) (i j : I)
    (p : ∀ x, ‖comm h (A i) (A j) x‖ ≤ c*‖x‖) :
    ‖curl h A (starField A v) i j‖ ≤
      ‖curl h (backwards A) v i j‖ + h*(c*‖v i‖ + c*‖v j‖) := by
  rw [eq_sub_of_add_eq (star_curl hh A v i j)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,add_comm]
  have q := (norm_add_le _ _).trans (add_le_add (p (v i)) (p ((A i).symm (v j))))
  rw [LinearIsometryEquiv.norm_map] at q
  exact add_le_add_right (mul_le_mul_of_nonneg_left q hh.le) _

#print axioms star_div
#print axioms star_curl
#print axioms star_control

end YMCS.Peak.Shift
