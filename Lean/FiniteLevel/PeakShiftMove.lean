import PeakShiftStar
/-!
# Commuting a lattice derivative through contractions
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
def diff (h : ℝ) (S : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E :=
  h⁻¹ • (S.toLinearEquiv.toLinearMap - LinearMap.id)

lemma diff_eq (h : ℝ) (S : E ≃ₗᵢ[ℝ] E) (x : E) : diff h S x = D h S x := rfl

def Short (J : E →ₗ[ℝ] E) := ∀ x, ‖J x‖ ≤ ‖x‖
def Slides (h : ℝ) (S : E ≃ₗᵢ[ℝ] E) (J : E →ₗ[ℝ] E) (b : ℝ) :=
  ∀ x, ‖diff h S (J x) - J (diff h S x)‖ ≤ b * ‖x‖

lemma Short.comp (hj : Short J) (hk : Short K) : Short (J.comp K) :=
  fun x => (hj _).trans (hk x)

theorem Slides.comp (hj : Slides h S J a) (hk : Slides h S K b)
    (nj : Short J) (nk : Short K) (ha : 0 ≤ a) :
    Slides h S (J.comp K) (a+b) := by
  intro x
  simp only [LinearMap.comp_apply,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (J (diff h S (K x))) _).trans ?_
  rw [← map_sub J]
  exact add_le_add ((hj _).trans (mul_le_mul_of_nonneg_left (nk x) ha))
    ((nj _).trans (hk _))

theorem Slides.symm (hj : Slides h S J b) : Slides h S.symm J b := by
  intro x
  have eq : S (diff h S.symm (J x) - J (diff h S.symm x)) =
      -(diff h S (J (S.symm x)) - J (diff h S (S.symm x))) := by
    simp only [diff_eq,D,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply]
    module
  rw [← S.norm_map (_ - _),eq,norm_neg,← S.symm.norm_map x]
  exact hj _

theorem Slides.estimate (hj : Slides h S J b) (nj : Short J) (x : E) :
    ‖diff h S (J x)‖ ≤ b*‖x‖ + ‖diff h S x‖ :=
  (norm_le_norm_sub_add _ (J (diff h S x))).trans (add_le_add (hj _) (nj _))

#print axioms Slides.comp
#print axioms Slides.symm
#print axioms Slides.estimate

end YMCS.Peak.Shift
