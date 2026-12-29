import LoopTimeChargeSandwich
/-!
# On the winding theory every high-character insertion vanishes after compression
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
variable [f.NeBot] (h : G.HasLimit f k S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem compressed_zero (i : ℕ) (l : 2*k < m) :
    compress A.flow (operator A i (wilsonPoly m)) = 0 :=
  compress_ext A _ (fun x y => middle_zero A h a v l i _ _ (shifted_marks x y zero_lt_one))

theorem compressed_mode (i : ℕ) (l : 2*k < m) :
    compress A.flow (operator A i (Chebyshev.U ℂ m)) = 0 := by
  have z := compressed_zero A h a v i l
  rw [wilsonPoly,operator,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
    one_mul] at z
  have b : ((m:ℂ)+1)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show m+1 ≠ 0 by omega))
  apply ContinuousLinearMap.ext
  intro x
  have u := DFunLike.congr_fun z x
  rw [compress_apply,_root_.smul_apply,map_smul,_root_.zero_apply] at u
  exact (smul_eq_zero.mp u).resolve_left b

end Charge

#print axioms Charge.compressed_zero
#print axioms Charge.compressed_mode

end YMCS.Torus.WilsonLoop.Time
