import StripCutWordBandEventL2WilsonDispTwistFisherPhysical
/-! Local lower bounds for any excitation or departure from the scalar reconstruction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Fisher
open Conditional Block
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {o : Fin 2}
open Conditional
variable {M : ℕ} {u r s : ℝ}

variable {l : ℝ}

theorem selected (w : Scales α R g L ψ φ) (y : ∀ i, 0 < Z i)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀)
    (e : Excited A₀ ∨ ¬ ScalarSpace A₀) : Necessary g k α R L P Q Z ψ φ := by
  obtain ⟨p₀,z₀,a₀,q₀,l₀,v₀,t₀⟩ := w
  have w : Scales α R g L ψ φ := ⟨p₀,z₀,a₀,q₀,l₀,v₀,t₀⟩
  rcases e with e|e
  · have z := (Wilson.selected d p₀ z₀ q₀ a₀ l₀).2.1
    obtain ⟨i,c,p,h⟩ := z.mass.mp e
    apply necessary w p _ (y i)
    filter_upwards [all_lengths w p (often_hit p h)] with a f
    filter_upwards [f] with t r
    exact fun o n l => (r o n l).2
  obtain ⟨i,c,p,h⟩ := Conditional.survives w d e
  exact necessary w p h (y i)

end Fisher

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
