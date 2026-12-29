import LoopTimeAuxSchur
/-!
# Regroup the enlarged cycle by physical and auxiliary coordinates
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

abbrev T (n : ℕ) := Fin (n+1)

def regroup (A : Mat ((I ⊕ Unit) × T n)) :=
  let e := (Equiv.sumProdDistrib I Unit (T n)).symm
  A.submatrix e e

omit [DecidableEq I] in
lemma regroup_mul (A B : Mat ((I ⊕ Unit) × T n)) :
    regroup (A*B) = regroup A * regroup B := by
  unfold regroup
  rw [submatrix_mul_equiv]

omit [Fintype I] [DecidableEq I] in
lemma regroup_diagonal (P : T n → Mat I) (V : T n → Matrix I Unit ℂ)
    (U : T n → Matrix Unit I ℂ) (D : T n → Mat Unit) :
    regroup (blockDiagonal fun t => fromBlocks (P t) (V t) (U t) (D t)) =
      fromBlocks (blockDiagonal P) (blockDiagonal V) (blockDiagonal U) (blockDiagonal D) := by
  ext (⟨i,t⟩|⟨i,t⟩) (⟨j,s⟩|⟨j,s⟩) <;> simp [regroup,blockDiagonal_apply]

lemma regroup_shift (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    regroup (TimeCycle.shift (I ⊕ Unit) ℂ n) =
      fromBlocks (TimeCycle.shift I ℂ n) 0 0 (seam n) := by
  ext (⟨i,t⟩|⟨i,t⟩) (⟨j,s⟩|⟨j,s⟩) <;> simp [regroup,seam,Seam.seam_entry,Seam.move]

end Aux
end Charge

#print axioms Charge.Aux.regroup_mul
#print axioms Charge.Aux.regroup_diagonal
#print axioms Charge.Aux.regroup_shift

end YMCS.Torus.WilsonLoop.Time
