import LoopTimeAuxMatrix
/-!
# All particle numbers at once on an arbitrary enlarged spin space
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

def exterior (A : Mat I) : Mat (Fock.Slices I) :=
  blockDiagonal' (fun k : Fin (Fintype.card I+1) => Fock.lift k.val A)

omit [DecidableEq I] in
lemma ext_mul (A B : Mat I) : exterior (A*B) = exterior A * exterior B := by
  simp only [exterior,Fock.multiply,blockDiagonal'_mul]

omit [DecidableEq I] in
lemma ext_adj (A : Mat I) : exterior Aᴴ = (exterior A)ᴴ := by
  simp only [exterior,Fock.adjoint,blockDiagonal'_conjTranspose]

lemma ext_unit : exterior (1 : Mat I) = 1 := by
  simp only [exterior,Fock.id_sector]
  exact blockDiagonal'_one

omit [DecidableEq I] in
lemma ext_positive {A : Mat I} (h : A.PosSemidef) : (exterior A).PosSemidef :=
  sum_positive (fun _ => Fock.positive _ h)

omit [DecidableEq I] in
lemma ext_continuous : Continuous (exterior (I:=I)) := by
  apply Continuous.matrix_blockDiagonal'
  apply continuous_pi
  intro k
  apply continuous_matrix
  intro i j
  exact (continuous_id.matrix_submatrix (Sector.pick i) (Sector.pick j)).matrix_det

omit [DecidableEq I] in
lemma ext_product (A : T n → Mat I) (t : T n) :
    partialProduct (fun u => exterior (A u)) t = exterior (partialProduct A t) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ s h => rw [first,h,first,ext_mul]

lemma ext_trace (A : Mat I) : trace (exterior A) = det (1+A) := by
  rw [exterior,trace_blockDiagonal',Fock.sum_trace]

end Aux
end Charge

#print axioms Charge.Aux.ext_mul
#print axioms Charge.Aux.ext_adj
#print axioms Charge.Aux.ext_unit
#print axioms Charge.Aux.ext_positive
#print axioms Charge.Aux.ext_continuous
#print axioms Charge.Aux.ext_product
#print axioms Charge.Aux.ext_trace

end YMCS.Torus.WilsonLoop.Time
