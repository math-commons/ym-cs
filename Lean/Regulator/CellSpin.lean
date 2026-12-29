import CellCoordinates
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

namespace Plane
open WilsonSlice
variable {N : Shape} {n : ℕ}

def body : I ⊕ I → I := Sum.elim id id
def spin : I ⊕ I → Torus.Spin := Sum.elim (fun _ => 0) (fun _ => 1)

def entry (X : Mat I) (i : Axis) (a b : I ⊕ I) : ℂ :=
  ((1 - gamma i) (spin a) (spin b) / 2) * X (body a) (body b) +
  ((1 + gamma i) (spin a) (spin b) / 2) * Xᴴ (body a) (body b)

variable [DecidableEq I]

def spinor (X : Axis → Mat I) : Mat (I ⊕ I) :=
  Matrix.of fun a b => (if a = b then 2 else 0) - ∑ i, entry (X i) i a b

set_option maxHeartbeats 600000 in
omit [Fintype I] in
theorem blocks (X : Axis → Mat I) :
    spinor X = fromBlocks (center (X 0) (X 1) - (X 2)ᴴ)
      (corner (X 0) (X 1)) (-(corner (X 0) (X 1))ᴴ)
      (center (X 0) (X 1) - X 2) := by
  ext (i|i) (j|j) <;>
    simp [spinor,Fin.sum_univ_succ,entry,body,spin,gamma,center,LatticeTrace.spatial,corner,
      Matrix.one_apply,Complex.real_smul,Complex.conj_I] <;>
    (try split_ifs) <;> ring

end Plane

end Bridge

end
end YMCS.Torus
