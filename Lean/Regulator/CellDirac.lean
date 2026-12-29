import CellState
import CellStack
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

variable (e : (N 2).val = n+1)

def B (X : Links N) := center (A X 0) (A X 1)
def C (X : Links N) := corner (A X 0) (A X 1)
def M (X : Links N) := layer (B X) (C X)

lemma M_positive (X : Links N) : (M X).PosSemidef :=
  spatial_positive _ _ (spatial X 0) (spatial X 1)
lemma M_continuous : Continuous (M (N := N)) :=
  spatial_layer (A_cont 0) (A_cont 1)

/-- These are the entries of the periodic Wilson matrix with all
three negative seams, including when a side has length one. -/
theorem identifies (U : Field N) :
    (dirac U).submatrix (pack e) (pack e) =
      GaugeTime.dirac (fun t => B (links e U t)) (fun t => C (links e U t))
        (fun t => colour (line e U t)) := by
  have x : shiftOn e U 0 = blockDiagonal (fun t => A (links e U t) 0) := along e U 0
  have y : shiftOn e U 1 = blockDiagonal (fun t => A (links e U t) 1) := along e U 1
  rw [regroups,blocks,x,y,diagonal_center,diagonal_corner,across_star,across]
  rfl

theorem trace_identity (U : Field N) :
    (dirac U).det =
    (TimeCycle.partialProduct
      (fun t => turn (colour (line e U t)) * M (links e U t)) (Fin.last n)).trace := by
  unfold M
  rw [← det_submatrix_equiv_self (pack e),identifies,thermal]
  exact (LatticeTrace.full_trace (-1) (fun t => A (links e U t) 0)
    (fun t => A (links e U t) 1) (fun t => C (links e U t))
    (fun t x => (line e U t x).val) le_rfl
    (fun t => spatial _ 0) (fun t => spatial _ 1)
    (fun t x => colour_data _)).1

end Plane

end Bridge

end
end YMCS.Torus
