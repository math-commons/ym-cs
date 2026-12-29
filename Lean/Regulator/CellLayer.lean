import CellCopiesTurn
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

variable [DecidableEq I]

lemma layer_continuous {B C : X → Mat I} (b : Continuous B) (c : Continuous C) :
    Continuous (fun x => layer (B x) (C x)) := by
  have t : Continuous (fun x => top (C x)) := by
    apply continuous_matrix
    rintro i (j|j)
    · exact continuous_const
    · exact (c.matrix_elem i j).neg
  apply Continuous.matrix_blockDiagonal'
  apply continuous_pi
  intro k
  apply continuous_matrix
  intro i j
  exact (b.matrix_fromBlocks (t.matrix_submatrix id (Sector.pick j))
    (t.matrix_submatrix id (Sector.pick i)).matrix_conjTranspose.neg
    ((continuous_const.matrix_mul b).matrix_mul continuous_const)).matrix_det

def center (A D : Mat I) := LatticeTrace.spatial A D (-1)
def corner (A D : Mat I) : Mat I :=
  (-Complex.I/2) • (A-Aᴴ) - (1/2:ℂ) • (D-Dᴴ)

lemma spatial_layer {A D : X → Mat I} (a : Continuous A) (d : Continuous D) :
    Continuous (fun x => layer (center (A x) (D x)) (corner (A x) (D x))) := by
  apply layer_continuous
  · exact continuous_const.sub ((continuous_const (y := (1/2:ℝ))).smul
      (((a.add a.matrix_conjTranspose).add d).add d.matrix_conjTranspose))
  exact ((continuous_const (y := -Complex.I/2)).smul (a.sub a.matrix_conjTranspose)).sub
    ((continuous_const (y := (1/2:ℂ))).smul (d.sub d.matrix_conjTranspose))

theorem spatial_positive (A D : Mat I) (a : Aᴴ * A = 1) (d : Dᴴ * D = 1) :
    (layer (center A D) (corner A D)).PosSemidef :=
  layer_positive _ (LatticeTrace.positive A D (-1) a d le_rfl)

end Bridge

end
end YMCS.Torus
