import CellTrial
import CellSignedLaw
import CellPowers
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

theorem trace_lower (p : 0 ≤ β) (j r : ℕ) (N : Shape) :
    ∃ z : ℝ, (∫ U : Field N, charge β j r U ∂prior N) = ↑z ∧
      sliceCost β N ^ (N 2).val ≤ z := by
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (N 2).pos.ne'
  obtain ⟨J,f,d,b,F,h,q⟩ := unpaired (filled (Row N)) r
  obtain ⟨I,u,⟨T⟩⟩ := choose_gate (model (N := N) p j h)
  obtain ⟨z,a,w⟩ := trace_floor (T.Q 1) b T.positive (slice_pos β N) (gram_bound q T 1)
    (trial q T 1) (n+1)
  rw [T.trace_powers] at a
  refine ⟨z,(charged e p j h).trans a,?_⟩
  rw [e]
  exact w

end Plane

end Bridge

end
end YMCS.Torus
