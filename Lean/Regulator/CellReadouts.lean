import CellQuote
import CellOccupy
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

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Plane
variable {N : Shape} {n : ℕ}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {F : AllMat (Row N) → WilsonSlice.Mat J}

variable (e₀ : (N 2).val = n+1) {p : 0 ≤ β} {h : Copies K.natAbs F}
    (T : Gate (model p j h) I) [DecidableEq I]

include e₀

theorem pure_trace :
    trace ((T.heat (sides N))^(n+1)) = (partition β K j N : ℂ) := by
  rw [T.trace_powers]
  simpa only [one_smul,empty_price] using
    evaluate e₀ p j h Mask.empty (fun _ => 1) (fun _ => rfl)

theorem marked_trace {f : Probe} (z : block r 2 f) (c : r < n) :
    trace (T.value (sides N) (probe N r f) * (T.heat (sides N))^(n-r)) =
      (price β K j N f : ℂ) := by
  rw [T.occupy _ c]
  exact evaluate e₀ p j h f (fun a => (probe N r f).f (crop r (openAt a) 0))
    (single e₀ z c.le)

theorem tiled_trace {f : Probe} (z : block r 2 f) {i : ℕ} (hi : 0 < i)
    (hn : n+1 = 2*i*(r+1)) :
    let A := T.value (sides N) (probe N r f)
    trace ((Aᴴ * A)^i) = (price β K j N (expand r 2 i f) : ℂ) := by
  dsimp only
  rw [T.alternating _ hi hn]
  exact evaluate e₀ p j h (expand r 2 i f)
    (fun a => ∏ u ∈ range i, piece (probe N r f) (openAt a) u) (array e₀ z hn)

end Chart

end Bridge

end
end YMCS.Torus
