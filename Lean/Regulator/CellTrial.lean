import CellTestLine
import CellEigen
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
open scoped Kronecker

namespace Plane
open Vacuum.Forest.Coupling
variable {N : Shape} {n j r : ℕ} {β : ℝ} {F : AllMat (Row N) → Mat J}

open Strip
variable [DecidableEq J] {b : J} {p : 0 ≤ β}
    {h : Amplifies (fun z => z^r) F} (q : Keeps (filled _) b F)
    (T : Gate (model p j h) I)

def sliceCost (β : ℝ) (N : Shape) := bondCost β N ^ 2 * floorCost β N

lemma slice_pos (β : ℝ) (N : Shape) : 0 < sliceCost β N :=
  mul_pos (pow_pos (bond_low _ _) _) (floor_low _ _)

include q in
lemma trial (y : Links N) :
    sliceCost β N ≤ (((T.Q y)ᴴ * T.heat (sides N) * T.Q y) b b).re := by
  refine mean_lower (T.integrable Mask.empty) (T.Q y) b ?_
  intro a
  simp only [Mask.empty,one_smul,Gate.sealed,core,chain,read_eq _ 0 (by decide : 0 < 1)]
  refine le_trans ?_ (congrArg Complex.re (ray q T y (fst a))).symm.le
  rw [Complex.ofReal_re]
  exact mul_le_mul (pow_le_pow_left₀ (bond_low _ _).le
    (folded_bounds p j y _).1 2) (area_lower p j _) (floor_low _ _).le
    (sq_nonneg _)

end Plane

end Bridge

end
end YMCS.Torus
