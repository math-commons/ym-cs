import LoopTimeChargePower
/-!
# Polynomial Wilson operators applied to the vacuum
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

def operator (i : ℕ) (P : Polynomial ℂ) := aeval (A.M i) P

def vector (i : ℕ) (P : Polynomial ℂ) := operator A i P A.vacuum

lemma vector_add (i : ℕ) (P Q : Polynomial ℂ) :
    vector A i (P+Q) = vector A i P + vector A i Q := by
  simp [vector,operator]

lemma vector_monomial (i n : ℕ) (a : ℂ) :
    vector A i (Polynomial.monomial n a) = a • ((A.M i ^ n) A.vacuum) := by
  rw [vector,operator,← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
  change (algebraMap ℂ (E →L[ℂ] E) a) ((A.M i ^ n) A.vacuum) = _
  rw [Algebra.algebraMap_eq_smul_one,_root_.smul_apply]
  rfl

end Charge

#print axioms Charge.vector_add
#print axioms Charge.vector_monomial

end YMCS.Torus.WilsonLoop.Time
