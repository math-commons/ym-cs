import PeakShiftStrip
/-!
# Contractive averages of covariant translates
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
def mean (T : E ≃ₗᵢ[ℝ] E) (n : ℕ) : E →ₗ[ℝ] E :=
  (n:ℝ)⁻¹ • ∑ j ∈ range n, iterate T j

lemma mean_apply (T : E ≃ₗᵢ[ℝ] E) (n : ℕ) (x : E) :
    mean T n x = (n:ℝ)⁻¹ • ∑ j ∈ range n, iterate T j x := by
  simp [mean,LinearMap.sum_apply]

lemma average (hn : 0 < n) (f : ℕ → E) (bd : ∀ j < n, ‖f j‖ ≤ b) :
    ‖(n:ℝ)⁻¹ • ∑ j ∈ range n, f j‖ ≤ b := by
  have hp : (0:ℝ) < n := by positivity
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun j hj => bd j (mem_range.mp hj))).trans_eq
    (by simp [nsmul_eq_mul]))

lemma mean_short (T : E ≃ₗᵢ[ℝ] E) (hn : 0 < n) : Short (mean T n) := by
  intro x
  rw [mean_apply]
  exact average hn _ (fun j _ => iterate_short T j x)

theorem Curved.mean_slide (p : Curved h S T c) (hh : 0 < h) (hc : 0 ≤ c) (hn : 0 < n) :
    Slides h S (mean T n) (n*(h*c)) := by
  intro x
  rw [mean_apply,mean_apply,map_smul,map_sum,← smul_sub,← sum_sub_distrib]
  apply average hn
  intro j hj
  refine (p.iterated hh hc j x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (by positivity)) (norm_nonneg _)

#print axioms mean_short
#print axioms Curved.mean_slide

end YMCS.Peak.Shift
