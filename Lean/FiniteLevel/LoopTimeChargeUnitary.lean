import LoopTimeChargeImages
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
/-!
# Realizing the winding operator as the Hermitian part of a unitary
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

open scoped InnerProductSpace
lemma unitary_real (i : ℕ) : ∃ R : E →L[ℂ] E, R ∈ unitary (E →L[ℂ] E) ∧
    R + star R = A.M i + A.M i := by
  let M : selfAdjoint (E →L[ℂ] E) := ⟨A.M i,A.adjoint i⟩
  have p : ‖M‖ ≤ 1 := A.short i
  let R := selfAdjoint.unitarySelfAddISMul M p
  refine ⟨R,R.property,?_⟩
  dsimp only [R]
  rw [selfAdjoint.star_coe_unitarySelfAddISMul]
  change (M.val + Complex.I • CFC.sqrt (1-M.val^2)) + (M.val - Complex.I • CFC.sqrt (1-M.val^2)) = M.val + M.val
  abel

lemma power_norm {R : E →L[ℂ] E} (h : R ∈ unitary (E →L[ℂ] E)) (x : E) (n : ℕ) :
    ‖(R^n) x‖ = ‖x‖ := by
  have b := (pow_mem h n).1
  have q : ContinuousLinearMap.adjoint (R^n) * R^n = 1 := b
  have y : ⟪(R^n) x,(R^n) x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← mul_apply_eq_comp,q]
    rfl
  have p := congrArg Complex.re y
  simp only [← RCLike.re_to_complex,inner_self_eq_norm_sq] at p
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp p

end Charge

#print axioms Charge.unitary_real
#print axioms Charge.power_norm

end YMCS.Torus.WilsonLoop.Time
