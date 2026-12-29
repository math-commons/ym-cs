import LoopTimePackets
/-!
# Exact contact term and the failure of compression to preserve a square
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

variable [CompleteSpace E]

lemma corner (x y : E) :
    ⟪x,y⟫_ℂ - ⟪project A x,project A y⟫_ℂ =
    ⟪x - (project A x:E),y - (project A y:E)⟫_ℂ := by
  have e := project_inner A x (project A y)
  have d := inner_project A (project A x) y
  have k := (support A).coe_inner (project A x) (project A y)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,← e,← d,← k,sub_self,sub_zero]

lemma contact_weight (x : E) :
    ‖x‖^2 - ‖project A x‖^2 = ‖x - (project A x:E)‖^2 := by
  have h := congrArg Complex.re (corner A x x)
  rw [Complex.sub_re] at h
  simpa only [← RCLike.re_to_complex,inner_self_eq_norm_sq] using h

lemma no_loss (x : E) :
    ‖project A x‖^2 = ‖x‖^2 ↔ x ∈ support A := by
  rw [eq_comm,← sub_eq_zero,contact_weight,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,eq_comm]
  exact Submodule.starProjection_eq_self_iff

theorem weak_limit (x y : E) :
    Tendsto (fun t => ⟪x,A.T t y⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪project A x,project A y⟫_ℂ) := by
  rw [project_inner]
  exact tendsto_const_nhds.inner (right_limit A _)

theorem square_loss {B : E →L[ℂ] E} (b : IsSelfAdjoint B) (x : support A) :
    (⟪x,(compress A (B^2) - compress A B ^ 2) x⟫_ℂ).re =
      ‖B x - (project A (B x):E)‖^2 := by
  have v : ContinuousLinearMap.adjoint B = B := b
  have y : ContinuousLinearMap.adjoint (compress A B) = compress A B :=
    compress_selfadjoint A b
  rw [_root_.sub_apply,inner_sub_right,Complex.sub_re,← contact_weight,
    pow_two,pow_two,mul_apply_eq_comp,compress_apply,inner_project,
    mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left (compress A B),v,y,compress_apply]
  exact congrArg₂ (· - ·) (inner_self_eq_norm_sq (𝕜:=ℂ) _) (inner_self_eq_norm_sq (𝕜:=ℂ) _)

theorem preserves_square {B : E →L[ℂ] E} (b : IsSelfAdjoint B) :
    compress A (B^2) = compress A B ^ 2 ↔ ∀ x : support A, B x ∈ support A := by
  constructor
  · intro h x
    have y := square_loss A b x
    rw [h,sub_self,_root_.zero_apply,inner_zero_right,Complex.zero_re] at y
    rw [← no_loss,eq_comm,← sub_eq_zero,contact_weight,y.symm]
  intro h
  apply ContinuousLinearMap.ext
  intro x
  rw [pow_two,pow_two,mul_apply_eq_comp,compress_apply,compress_apply,
    compress_apply,mul_apply_eq_comp,project_mem A (h x)]

end Transfer

#print axioms Transfer.corner
#print axioms Transfer.contact_weight
#print axioms Transfer.no_loss
#print axioms Transfer.weak_limit
#print axioms Transfer.square_loss
#print axioms Transfer.preserves_square

end YMCS.Torus.WilsonLoop.Time
