import CloverShellChargeHeat
import MassRead
/-! Realizing the unpaired trace on a thermal grid keeps the modulus of the single insertion. -/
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

structure SignedSystem (β : ℝ) (l j r : ℕ) where
  W : Cut.Boxes (r+1)
  eq : ∀ s a b, W.Z s a b = Chart.signedSum β l j (dim (ticks r s) (ticks r a) (ticks r b))
  heat : ∀ a b, SignedPanel β l j a b (W.heat (units r a) (units r b))

theorem charged_grid (p : 0 ≤ β) (l j r : ℕ) : Nonempty (SignedSystem β l j r) := by
  choose H h using heat_exists p l j
  let W : Cut.Boxes (r+1) := {
    width := by omega
    Z := fun s a b => Chart.signedSum β l j (dim (ticks r s) (ticks r a) (ticks r b))
    pos := fun _ _ _ _ _ _ => signed_pos p _ _ _
    swap := fun _ _ _ _ _ _ => signed_swap _ _ _
    cycle := fun _ _ _ _ _ _ => signed_cycle _ _ _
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
  change SignedPanel _ _ _ _ _ (H _ _)
  rw [ticks_units,ticks_units]
  exact h _ _

theorem SignedSystem.occupied (T : SignedSystem β l j r) (a b : ℕ)
    (g : 2*(r+1) ≤ s) (z : block r 2 f) :
    ∃ A, T.W.tested (units r s) (units r a) (units r b) ‖rawZ β l j (dim s a b) f‖ A ∧
      ∀ i, 0 < i → sewn A i ≤ ‖rawZ β l j (dim (span r i) a b) (expand r 2 i f)‖ := by
  obtain ⟨A,y,q⟩ := (T.heat a b).2 r f z
  refine ⟨A,⟨s-(r+1),by omega,Chart.gap g,?_⟩,fun i hi => (q i hi).le.trans (Complex.re_le_norm _)⟩
  rw [y _ (by omega)]

end Unpaired

end YMCS.Marked.Shell
end
