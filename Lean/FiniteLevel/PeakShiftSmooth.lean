import PeakShiftMean
/-!
# Telescoping gives the one-axis derivative bound
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
def Regular (h : ℝ) (S : E ≃ₗᵢ[ℝ] E) (J : E →ₗ[ℝ] E) (m : ℝ) :=
  ∀ x, ‖diff h S (J x)‖ ≤ m * ‖x‖

theorem telescope (h : ℝ) (T : E ≃ₗᵢ[ℝ] E) (n : ℕ) (x : E) :
    diff h T (mean T n x) = (n:ℝ)⁻¹ • h⁻¹ • (iterate T n x - x) := by
  rw [mean_apply,map_smul,map_sum]
  have e (j : ℕ) : diff h T (iterate T j x) = h⁻¹ • (iterate T (j+1) x - iterate T j x) :=
    rfl
  simp only [e,← smul_sum]
  rw [sum_range_sub (fun j => iterate T j x)]
  rfl

theorem mean_smooth (hh : 0 < h) (hn : 0 < n) (S : E ≃ₗᵢ[ℝ] E) :
    Regular h S (mean S n) (2/(n*h)) := by
  intro x
  rw [telescope,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹),abs_of_pos (by positivity : 0 < h⁻¹)]
  have a₀ := (norm_sub_le (iterate S n x) x).trans (add_le_add_left (iterate_short S n x) _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a₀
    (by positivity : 0 ≤ h⁻¹)) (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
      (by rw [div_eq_mul_inv,mul_inv]; ring)

theorem Regular.symm (hj : Regular h S J m) : Regular h S.symm J m := by
  intro x
  have e : S (diff h S.symm (J x)) = -diff h S (J x) := by
    simp only [diff_eq,D,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply]
    module
  rw [← S.norm_map,e,norm_neg]
  exact hj x

#print axioms telescope
#print axioms mean_smooth
#print axioms Regular.symm

end YMCS.Peak.Shift
