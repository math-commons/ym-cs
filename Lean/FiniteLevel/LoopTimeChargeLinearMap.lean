import LoopTimeChargeDeficit
/-!
# Time-zero compression as a linear map on the Wilson polynomial algebra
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
abbrev Active := Transfer.support A.flow

def compressed (i : ℕ) : Polynomial ℂ →ₗ[ℂ] (Active A →L[ℂ] Active A) where
  toFun P := compress A.flow (operator A i P)
  map_add' P Q := by
    rw [operator,operator,operator,map_add]
    apply ContinuousLinearMap.ext
    intro x
    rw [compress_apply,_root_.add_apply,map_add]
    rfl
  map_smul' c P := by
    rw [operator,operator,map_smul]
    apply ContinuousLinearMap.ext
    intro x
    rw [compress_apply,_root_.smul_apply,map_smul]
    rfl

lemma compressed_X (i : ℕ) : compressed A i X = compress A.flow (A.M i) := by
  change compress A.flow (aeval (A.M i) X) = _
  rw [aeval_X]

lemma compressed_one (i : ℕ) : compressed A i 1 = 1 := by
  change compress A.flow (aeval (A.M i) (1:Polynomial ℂ)) = _
  rw [map_one]
  apply ContinuousLinearMap.ext
  intro x
  exact project_self A.flow x

end Charge

#print axioms Charge.compressed_X
#print axioms Charge.compressed_one

end YMCS.Torus.WilsonLoop.Time
