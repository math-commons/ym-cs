import CellTicks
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

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {s a b : ℕ} {f : Probe}


open YMCS.StripPrice.Cut

structure System (β : ℝ) (K : ℤ) (j r : ℕ) where
  W : Boxes (r+1)
  eq : ∀ s a b, W.Z s a b = cost β K j (ticks r s) (ticks r a) (ticks r b) .empty
  heat : ∀ a b, Panel β K j a b (W.heat (units r a) (units r b))

theorem system (p : 0 ≤ β) (K : ℤ) (j r : ℕ) : Nonempty (System β K j r) := by
  choose H h using panel_exists p K j
  let W : Boxes (r+1) := {
    width := by omega
    Z := fun s a b => cost β K j (ticks r s) (ticks r a) (ticks r b) .empty
    pos := fun _ _ _ _ _ _ => positive p _ _ _
    swap := fun _ _ _ _ _ _ => empty_swap _ _ _
    cycle := fun _ _ _ _ _ _ => empty_cycle _ _ _
    heat := fun a b => H (ticks r a) (ticks r b)
    read := by
      intro s a b i _ _ n z
      have q : 0 < (n : ℝ) := z ▸ mul_pos (by linarith [i.1]) (by positivity)
      have t : ticks r s = n := by rw [ticks,z,Nat.floor_natCast]
      rw [t]
      exact (h _ _).1 n (by exact_mod_cast q)
  }
  refine ⟨W,fun _ _ _ => rfl,?_⟩
  intro a b
  change Panel _ _ _ _ _ (H _ _)
  rw [ticks_units,ticks_units]
  exact h _ _

end Chart

end Bridge

end
end YMCS.Torus
