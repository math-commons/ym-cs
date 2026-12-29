import LoopTimeAuxSheet
/-!
# Continuity through all singular spatial pivots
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
omit [Fintype I] [DecidableEq I] in
lemma pad_cont : Continuous (pad (I:=I)) :=
  continuous_id.matrix_fromBlocks continuous_const continuous_const continuous_const

omit [Fintype I] in
lemma source_cont : Continuous (U (I:=I)) := by
  have t : Continuous (fun C : Mat I => WilsonSlice.top C) := by
    apply continuous_matrix
    rintro i (j|j)
    · exact continuous_const
    exact (continuous_id.matrix_elem i j).neg
  exact t.matrix_fromBlocks continuous_const continuous_const continuous_const

theorem sheet_cont : Continuous (fun r : Mat I × Mat I => sheet r.1 r.2) := by
  have b := (pad_cont (I:=I)).comp (continuous_fst (Y:=Mat I))
  have t := (source_cont (I:=I)).comp (continuous_snd (X:=Mat I))
  apply Continuous.matrix_blockDiagonal'
  apply continuous_pi
  intro k
  apply continuous_matrix
  intro i j
  exact (b.matrix_fromBlocks (t.matrix_submatrix id (Sector.pick j))
    (t.matrix_submatrix id (Sector.pick i)).matrix_conjTranspose.neg
    ((continuous_const.matrix_mul b).matrix_mul continuous_const)).matrix_det

def spinLink (W : Mat I) : Mat (Many I) := exterior (pad (rotation W))

omit [DecidableEq I] in
lemma link_cont : Continuous (spinLink (I:=I)) :=
  ext_continuous.comp (pad_cont.comp
    (continuous_id.matrix_conjTranspose.matrix_fromBlocks continuous_const continuous_const
      continuous_id.matrix_conjTranspose))

end Aux
end Charge

#print axioms Charge.Aux.pad_cont
#print axioms Charge.Aux.source_cont
#print axioms Charge.Aux.sheet_cont
#print axioms Charge.Aux.link_cont

end YMCS.Torus.WilsonLoop.Time
