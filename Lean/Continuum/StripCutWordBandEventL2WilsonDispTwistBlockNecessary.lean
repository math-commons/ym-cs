import StripCutWordBandEventL2WilsonDispTwistBlockField
/-! Every failure of the half-unit conclusion forces separation faster than any fixed exponential per strip. -/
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
namespace Block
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

def Departure (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ) (ψ φ : ℕ → ℕ) :=
  ∃ i u, 0 < u ∧ ∀ o, 0 < Spatial.width P Q i o → ∀ r : ℝ, 0 ≤ r →
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
      AllBlocks g k α R (L (φ a)) P Q Z i (ψ t) o u r ∧
      Lifted g k α R (L (φ a)) P Q Z i (ψ t) o u r

theorem departure (w : Scales α R g L ψ φ) (y : ∀ i, 0 < Z i)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀)
    (h : ¬ ScalarSpace A₀) : Departure g k α R L P Q Z ψ φ := by
  obtain ⟨i,c,p,z⟩ := Conditional.survives w d h
  refine ⟨i,amplitude c,amplitude_pos p,?_⟩
  intro o v r b
  filter_upwards [series w p z (y i) v r] with a f
  filter_upwards [f] with t e
  exact ⟨e,e.costs (w.beta t) b⟩

theorem departure_of_excited (w : Scales α R g L ψ φ) (y : ∀ i, 0 < Z i)
    (d : Detection g k α R L P Q Z ψ φ A₀) (h : Excited A₀) :
    Departure g k α R L P Q Z ψ φ := by
  obtain ⟨i,c,p,z⟩ := d.mass.mp h
  have b : Conditional.Survives g k α R L P Q Z ψ φ i c := by
    filter_upwards [all_lengths w p (often_hit p z)] with a f
    filter_upwards [f] with t e
    exact fun o n l => (e o n l).2
  refine ⟨i,amplitude c,amplitude_pos p,?_⟩
  intro o v r q
  filter_upwards [series w p b (y i) v r] with a f
  filter_upwards [f] with t e
  exact ⟨e,e.costs (w.beta t) q⟩

end Block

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
