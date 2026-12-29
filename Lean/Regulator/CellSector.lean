import CellCleavage
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle

variable {n : ℕ}

lemma sum_positive {T : S → Type} [∀ s, Fintype (T s)] [DecidableEq S]
    {P : ∀ s, Matrix (T s) (T s) ℂ} (p : ∀ s, (P s).PosSemidef) :
    (blockDiagonal' P).PosSemidef := by
  choose A h using fun s => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (p s).nonneg
  simp only [star_eq_conjTranspose] at h
  rw [funext h,blockDiagonal'_mul,← blockDiagonal'_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

lemma sum_product {T : S → Type} [∀ s, Fintype (T s)] [DecidableEq S]
    (P : Fin (n+1) → ∀ s, Matrix (T s) (T s) ℂ) (t : Fin (n+1)) :
    partialProduct (fun t => blockDiagonal' (P t)) t =
      blockDiagonal' (fun i => partialProduct (fun t => P t i) t) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t h => simp only [first,h,blockDiagonal'_mul]

abbrev Space (I : Type) [Fintype I] := Fock.Slices (I ⊕ I)
abbrev AllMat (I : Type) [Fintype I] := Matrix (Space I) (Space I) ℂ

def turn (V : Mat I) : AllMat I :=
  blockDiagonal' (fun k : Fin (Fintype.card (I ⊕ I)+1) =>
    Fock.lift k.val (rotation V))

variable [DecidableEq I]
def layer (B C : Mat I) : AllMat I :=
  blockDiagonal' (fun k : Fin (Fintype.card (I ⊕ I)+1) =>
    SliceWeight.weight k.val (top C) (bottom I) B)

lemma layer_positive {B : Mat I} (C : Mat I) (h : B.PosSemidef) :
    (layer B C).PosSemidef :=
  sum_positive fun _ => SliceWeight.nonnegative _ _ _ _ h

lemma thermal (B C V : Fin (n+1) → Mat I) :
    (partialProduct (fun t => turn (V t) * layer (B t) (C t)) (Fin.last n)).trace =
      WholeTrace.value B C V := by
  simp only [turn,layer,← blockDiagonal'_mul]
  rw [sum_product,trace_blockDiagonal']
  rfl

end Bridge

end
end YMCS.Torus
