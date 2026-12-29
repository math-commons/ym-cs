import PeakShiftBase
/-!
# Scaled differences, curvature, and the exact mixed commutator
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
lemma adjoint (S : E ≃ₗᵢ[ℝ] E) (x y : E) :
    ⟪S x, y⟫ = ⟪x, S.symm y⟫ := by
  simpa using (S.inner_map_map x (S.symm y))

lemma by_parts (h : ℝ) (S : E ≃ₗᵢ[ℝ] E) (x y : E) :
    ⟪D h S x, y⟫ = ⟪x, D h S.symm y⟫ := by
  rw [D,D,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,adjoint]

theorem cross (h : ℝ) (S T : E ≃ₗᵢ[ℝ] E) (x y : E) :
    ⟪D h S.symm x,D h T.symm y⟫ - ⟪D h T x,D h S y⟫ =
      -⟪T x, comm h S T (T.symm y)⟫ := by
  rw [by_parts,by_parts,LinearIsometryEquiv.symm_symm,← inner_sub_right,commute,
    ← T.inner_map_map,reverse_second,inner_neg_right]

#print axioms by_parts
#print axioms cross

end YMCS.Peak.Shift
