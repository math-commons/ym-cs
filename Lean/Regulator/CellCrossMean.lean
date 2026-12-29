import CellSandwich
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

open scoped Matrix.Norms.Operator
attribute [local instance] Strip.mENorm

theorem projected_heat (y z : Links N) :
    let R := pureGate q T
    (R.Q y)ᴴ * (T.heat (sides N) - R.heat (sides N)) * R.Q z = 0 := by
  intro R
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_eq_zero,Gate.heat,Gate.heat,Gate.value,Gate.value,
    ← mean_sandwich (T.integrable Mask.empty),← mean_sandwich (R.integrable Mask.empty)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [Mask.empty,one_smul,Gate.sealed,core,chain,read_eq _ 0 (by decide : 0 < 1)]
  exact singlet_cross q T y z (fst a)

end Plane

end Bridge

end
end YMCS.Torus
