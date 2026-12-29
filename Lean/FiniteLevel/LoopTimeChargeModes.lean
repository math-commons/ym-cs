import LoopTimeChargeJump
/-!
# Unnormalized character states and their polynomial actions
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

def modeVector (i m : ℕ) := vector A i (Chebyshev.U ℂ (m:ℤ))

lemma vector_c (i : ℕ) (a : ℂ) : vector A i (C a) = a • A.vacuum := by
  rw [← monomial_zero_left,vector_monomial,pow_zero]
  rfl

lemma vector_mul (i : ℕ) (P Q : Polynomial ℂ) :
    vector A i (P*Q) = operator A i P (vector A i Q) := by
  simp only [vector,operator,map_mul]
  rfl

lemma vector_scale (i : ℕ) (a : ℂ) (P : Polynomial ℂ) :
    vector A i (C a * P) = a • vector A i P := by
  rw [vector_mul,operator,aeval_C,Algebra.algebraMap_eq_smul_one,_root_.smul_apply]
  rfl

lemma mode_zero (i : ℕ) : modeVector A i 0 = A.vacuum := by
  simp [modeVector,vector,operator]

lemma mode_scale (i m : ℕ) : modeVector A i m = ((m:ℂ)+1) • windVector A i m := by
  rw [windVector,wilsonPoly,vector_scale,smul_inv_smul₀]
  · rfl
  exact_mod_cast (show m+1 ≠ 0 by omega)

end Charge

#print axioms Charge.vector_c
#print axioms Charge.vector_mul
#print axioms Charge.vector_scale
#print axioms Charge.mode_zero
#print axioms Charge.mode_scale

end YMCS.Torus.WilsonLoop.Time
