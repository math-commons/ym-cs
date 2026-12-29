import LoopTimeChargeLabels
/-!
# Exact scalar compression and zero fundamental at determinant level zero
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

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

open Transfer
variable [f.NeBot] (h : G.HasLimit f 0 S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem fundamental_zero (i : ℕ) :
    compress A.flow (A.M i) = 0 := by
  have z := compressed_zero A h a v i (by decide : 2*0 < 1)
  rwa [first_poly,operator,aeval_X] at z

theorem scalar_reading (i : ℕ) (P : Polynomial ℂ) :
    ∃ c : ℂ, compressed A i P = c • (1 : Active A →L[ℂ] Active A) := by
  have b : compressed A i P ∈ LinearMap.range (compressed A i) := ⟨_,rfl⟩
  rw [operator_range A h a v] at b
  have r (m : Fin (2*0+1)) : compressed A i (Chebyshev.U ℂ m.val) = 1 := by
    rw [show m.val = 0 by omega]
    simpa only [Nat.cast_zero,Chebyshev.U_zero] using compressed_one A i
  simp only [r,Set.range_const] at b
  obtain ⟨c,u⟩ := Submodule.mem_span_singleton.mp b
  exact ⟨c,u.symm⟩

theorem scalar_powers (i n : ℕ) :
    ∃ c : ℂ, Transfer.project A.flow ((A.M i ^ n) A.vacuum) =
      c • Transfer.project A.flow A.vacuum := by
  obtain ⟨c,r⟩ := scalar_reading A h a v i (X^n)
  change compress A.flow (operator A i (X^n)) = _ at r
  have z := DFunLike.congr_fun r (Transfer.project A.flow A.vacuum)
  rw [compress_apply,operator,map_pow,aeval_X,project_mem _ (invariant_mem _ A.fixed)] at z
  exact ⟨c,z⟩

end Charge

#print axioms Charge.fundamental_zero
#print axioms Charge.scalar_reading
#print axioms Charge.scalar_powers

end YMCS.Torus.WilsonLoop.Time
