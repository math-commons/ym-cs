import LoopTimeAuxPad
/-!
# Polynomial exterior layer including a free auxiliary coordinate at every pivot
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
abbrev Extra (I : Type) := X I ⊕ Unit
abbrev Many (I : Type) [Fintype I] := Fock.Slices (Extra I)

def U (C : Mat I) : Matrix (I ⊕ Unit) (Extra I) ℂ := fromBlocks (WilsonSlice.top C) 0 0 0
def L (I : Type) [DecidableEq I] : Matrix (I ⊕ Unit) (Extra I) ℂ :=
  fromBlocks (WilsonSlice.bottom I) 0 0 1

def sheet (B C : Mat I) : Mat (Many I) :=
  blockDiagonal' (fun k : Fin (Fintype.card (Extra I)+1) =>
    SliceWeight.weight k.val (U C) (L I) (pad B))

lemma sheet_positive {B : Mat I} (C : Mat I) (h : B.PosSemidef) :
    (sheet B C).PosSemidef :=
  sum_positive fun _ => SliceWeight.nonnegative _ _ _ _ (pad_positive h)

lemma sheet_free {B : Mat I} (C : Mat I) (h : IsUnit B) :
    SliceWeight.free (U C) (L I) (pad B) =
      pad (SliceWeight.free (WilsonSlice.top C) (WilsonSlice.bottom I) B) := by
  rw [SliceWeight.free,pad_inv h,SliceWeight.free]
  simp [pad,U,L,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_add]

lemma sheet_factor {B : Mat I} (C : Mat I) (h : IsUnit B) :
    sheet B C = B.det • exterior
      (pad (SliceWeight.free (WilsonSlice.top C) (WilsonSlice.bottom I) B)) := by
  simp only [sheet,SliceWeight.factor _ _ _ _ (pad_unit h),pad_det,sheet_free _ h,
    ← blockDiagonal'_smul,exterior]
  rfl

end Aux
end Charge

#print axioms Charge.Aux.sheet_positive
#print axioms Charge.Aux.sheet_free
#print axioms Charge.Aux.sheet_factor

end YMCS.Torus.WilsonLoop.Time
