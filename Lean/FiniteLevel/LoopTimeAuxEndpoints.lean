import LoopTimeAuxPhysical
/-!
# Source couplings for both temporal spin components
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
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open WilsonSlice
abbrev X (I : Type) := I ⊕ I

def ket (x : X I) : Matrix (X I) Unit ℂ := Matrix.single x () 1
def bra (x : X I) : Matrix Unit (X I) ℂ := Matrix.single () x 1

def leftAt (x : X I) (W : Mat I) : Matrix (X I) Unit ℂ :=
  match x with
  | .inl _ => 0
  | .inr i => -(rotation W * ket (.inr i))

def rightAt (x : X I) : Matrix (X I) Unit ℂ :=
  match x with
  | .inl i => -(ket (.inl i))
  | .inr _ => 0

omit [Fintype I] in
lemma ket_inl (i : I) :
    ket (.inl i) = fromRows (Matrix.single i () 1) (0:Matrix I Unit ℂ) := by
  ext (a|a) b <;> simp [ket,Matrix.single]

omit [Fintype I] in
lemma ket_inr (i : I) :
    ket (.inr i) = fromRows (0:Matrix I Unit ℂ) (Matrix.single i () 1) := by
  ext (a|a) b <;> simp [ket,Matrix.single]

lemma endpoint (x : X I) (B C W : Mat I) (h : W*Wᴴ=1) :
    WilsonSlice.pivot B C W * leftAt x W - WilsonSlice.incoming B C * rightAt x = ket x := by
  cases x with
  | inl i =>
    rw [leftAt,rightAt,WilsonSlice.incoming,ket_inl,Matrix.mul_zero,zero_sub,Matrix.mul_neg,neg_neg,
      fromBlocks_mul_fromRows]
    simp
  | inr i =>
    rw [leftAt,rightAt,Matrix.mul_zero,sub_zero,Matrix.mul_neg,← Matrix.mul_assoc,
      WilsonSlice.pivot,rotation,fromBlocks_multiply,ket_inr,fromBlocks_mul_fromRows]
    simp [Matrix.mul_assoc,h]

end Aux
end Charge

#print axioms Charge.Aux.ket_inl
#print axioms Charge.Aux.ket_inr
#print axioms Charge.Aux.endpoint

end YMCS.Torus.WilsonLoop.Time
