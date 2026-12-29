import CellSector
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

lemma colour_data (U : SU) :
    U.val.det = 1 ∧ U.valᴴ * U.val = 1 ∧ U.val * U.valᴴ = 1 := by
  have h := mem_specialUnitaryGroup_iff.mp U.property
  exact ⟨h.2,h.1.1,h.1.2⟩

lemma turn_cancel {V W Z : Mat I} (e : V*Wᴴ = Zᴴ) :
    (turn V)ᴴ * turn W = turn Z := by
  have q : (rotation V)ᴴ * rotation W = rotation Z := by
    simp [rotation,fromBlocks_conjTranspose,fromBlocks_multiply,e]
  simp only [turn, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
    ← Fock.adjoint, ← Fock.multiply, q]

variable [DecidableEq S]
def colour (g : S → SU) : Mat (Color × S) := blockDiagonal (fun i => (g i).val)

omit [Fintype S] in
lemma colour_continuous : Continuous (colour (S := S)) :=
  (continuous_pi fun i => (continuous_apply i).subtype_val).matrix_blockDiagonal

omit [Fintype S] in
lemma colour_inv (g : S → SU) : colour g⁻¹ = (colour g)ᴴ := by
  rw [colour,colour,blockDiagonal_conjTranspose]
  rfl

lemma colour_mul (g h : S → SU) : colour (g*h) = colour g * colour h := by
  rw [colour,colour,colour,← blockDiagonal_mul]
  rfl

lemma turn_continuous : Continuous (turn (I := I)) := by
  apply Continuous.matrix_blockDiagonal'
  apply continuous_pi
  intro k
  apply continuous_matrix
  intro i j
  exact (((continuous_id.matrix_conjTranspose.matrix_fromBlocks continuous_const
    continuous_const continuous_id.matrix_conjTranspose).matrix_submatrix
      (Sector.pick i) (Sector.pick j))).matrix_det

theorem rotation_fock : Rotation _ _ (fun v : S → SU => turn (colour v⁻¹)) where
  smooth i j := (turn_continuous.comp (colour_continuous.comp continuous_inv)).matrix_elem i j
  cancel a b := by
    apply turn_cancel
    have h := (LatticeTrace.temporal (fun i => (a i).val) (fun i => colour_data (a i))).2.1
    change (colour a)ᴴ * colour a = 1 at h
    rw [colour_inv,colour_inv,colour_inv,conjTranspose_conjTranspose,
      conjTranspose_conjTranspose,colour_mul,← Matrix.mul_assoc,h,Matrix.one_mul]

end Bridge

end
end YMCS.Torus
