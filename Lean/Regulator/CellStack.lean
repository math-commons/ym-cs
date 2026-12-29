import CellTemporal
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

variable [DecidableEq I]
omit [Fintype I] in
lemma diagonal_center (X Y : Fin (n+1) → Mat I) :
    center (blockDiagonal X) (blockDiagonal Y) =
      blockDiagonal (fun t => center (X t) (Y t)) := by
  ext ⟨i,t⟩ ⟨j,s⟩
  by_cases p : t = s
  · subst s
    simp [center,LatticeTrace.spatial,Matrix.one_apply,blockDiagonal_apply]
  · simp [center,LatticeTrace.spatial,blockDiagonal_apply,p]

omit [Fintype I] [DecidableEq I] in
lemma diagonal_corner (X Y : Fin (n+1) → Mat I) :
    corner (blockDiagonal X) (blockDiagonal Y) =
      blockDiagonal (fun t => corner (X t) (Y t)) := by
  ext ⟨i,t⟩ ⟨j,s⟩
  by_cases p : t = s
  · subst s
    simp [corner,blockDiagonal_apply]
  · simp [corner,blockDiagonal_apply,p]

end Plane

end Bridge

end
end YMCS.Torus
