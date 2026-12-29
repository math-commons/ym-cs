import LoopTimeChargeMidCeiling
/-!
# Strictly delayed histories detect every compressed bounded insertion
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

open Transfer

lemma sandwich_ext (B : E →L[ℂ] E)
    (p : ∀ x y, ⟪A.state (later 1 x), B (A.state (later 1 y))⟫_ℂ = 0) :
    (A.flow.T 1).comp (B.comp (A.flow.T 1)) = 0 := by
  apply ContinuousLinearMap.ext_on A.basis.total
  rintro _ ⟨y,rfl⟩
  apply A.basis.ext
  intro x
  rw [_root_.zero_apply,inner_zero_left,← inner_conj_symm,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← A.flow.symm,A.shift,A.shift,p,map_zero]

lemma compress_ext (B : E →L[ℂ] E)
    (p : ∀ x y, ⟪A.state (later 1 x), B (A.state (later 1 y))⟫_ℂ = 0) :
    compress A.flow B = 0 := by
  have h := sandwich_ext A B p
  have y : ∀ x ∈ (A.flow.T 1).range.topologicalClosure,
      (A.flow.T 1).comp B x = 0 := by
    intro x u
    have v : (A.flow.T 1).range ≤ ((A.flow.T 1).comp B).ker := by
      rintro _ ⟨w,rfl⟩
      exact DFunLike.congr_fun h w
    exact Submodule.topologicalClosure_minimal _ v ((A.flow.T 1).comp B).isClosed_ker u
  rw [closed_range _ zero_lt_one] at y
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact no_contact _ (compress A.flow B x).property zero_lt_one (by rw [compress_apply,propagate_project _ zero_lt_one]; exact y x x.property)

end Charge

#print axioms Charge.sandwich_ext
#print axioms Charge.compress_ext

end YMCS.Torus.WilsonLoop.Time
