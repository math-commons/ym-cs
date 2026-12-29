import CloverShellChargeRead
/-! The same positive heat matrix reads a single signed probe and all its alternating repetitions at fixed transverse lengths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical MatrixOrder ComplexOrder
open Matrix Torus.Bridge Torus.Bridge.Plane Torus.Bridge.Chart Torus.Bridge.Strip
open Torus.Vacuum Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open YMCS.StripPrice YMCS.StripPrice.Cut
namespace Unpaired
variable {i r j l s m d b : ℕ} {f : Probe}
variable {I J : Type} [Fintype I] [Fintype J]

variable {F : AllMat (Row N) → WilsonSlice.Mat J}
variable (e : (N 2).val = n+1) {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
    (T : Gate (Plane.model p j h) I) [DecidableEq I]

include e

theorem marked_charge (z : block r 2 f) (c : r < n) :
    trace (T.value (sides N) (Chart.probe N r f) * (T.heat (sides N))^(n-r)) =
      rawZ β l j N f := by
  rw [T.occupy _ c]
  exact read_signed e p j h f (fun a => (Chart.probe N r f).f (crop r (openAt a) 0))
    (Torus.Bridge.Chart.single e z c.le)

theorem tiled_charge (z : block r 2 f) (hi : 0 < i)
    (hn : n+1 = 2*i*(r+1)) :
    let A := T.value (sides N) (Chart.probe N r f)
    trace ((Aᴴ * A)^i) = rawZ β l j N (expand r 2 i f) := by
  dsimp only
  rw [T.alternating _ hi hn]
  exact read_signed e p j h (expand r 2 i f)
    (fun a => ∏ u ∈ range i, piece (Chart.probe N r f) (openAt a) u) (Torus.Bridge.Chart.array e z hn)

end Unpaired

end YMCS.Marked.Shell
end
