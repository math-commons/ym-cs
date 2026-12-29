import PeakShiftPair
/-!
# A finite covariant Weitzenbock identity with the exact plaquette term
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
def exterior (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) :=
  (∑ i, ∑ j, ‖curl h A v i j‖^2)/2

def full (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) :=
  ∑ i, ∑ j, ‖D h (A i) (v j)‖^2

def curvature (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) :=
  ∑ i, ∑ j, -⟪A j (v i), comm h (A i) (A j) ((A j).symm (v j))⟫

theorem expansion (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) :
    exterior h A v = full h A v -
      ∑ i, ∑ j, ⟪D h (A j) (v i),D h (A i) (v j)⟫ := by
  have e₀ (i j : I) :
      ‖curl h A v i j‖^2 = ‖D h (A i) (v j)‖^2 + ‖D h (A j) (v i)‖^2 -
        2 * ⟪D h (A j) (v i),D h (A i) (v j)⟫ := by
    rw [curl,norm_sub_rev,norm_sub_sq_real]
    ring
  simp only [exterior,e₀,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [sum_comm (f:=fun i j => ‖D h (A j) (v i)‖^2)]
  unfold full
  ring

theorem identity (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) :
    exterior h A v + ‖div h A v‖^2 = full h A v + curvature h A v := by
  rw [expansion,← real_inner_self_eq_norm_sq,div,sum_inner]
  simp only [curvature,← cross,sum_sub_distrib,inner_sum]
  ring

#print axioms expansion
#print axioms identity

end YMCS.Peak.Shift
