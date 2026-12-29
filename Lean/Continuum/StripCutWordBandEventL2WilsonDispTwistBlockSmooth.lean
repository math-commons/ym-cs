import StripCutWordBandEventL2WilsonDispTwistBlockModulus
/-! Only cofinal one-sided control of the normalized determinant integral is needed. -/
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

def StableAt (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R l : ℝ) (P Q Z : ℕ → ℝ)
    (i t : ℕ) (o : Fin 2) (ε δ : ℝ) :=
  ∃ x : Plane.Base (spatialShape α R l t),
    let A := ticksAt α R l t
    let m := leftTime α R l t
    let b := rightTime α R t
    let d := (2^Conditional.index α R (Z i) t:ℕ)
    let n := edgeScale α R P Q i t o
    ∀ V : SU, (d:ℝ)^2*(1-halfTrace V) ≤ δ →
      defect (Torus.beta g (α t)) k (rail A m b x o) d (loopAt A m b x o d) n V < ε

def Stable (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ) (ψ φ : ℕ → ℕ) :=
  ∀ i, ∃ o, 0 < Spatial.width P Q i o ∧ ∀ ε : ℝ, 0 < ε → ∃ δ > 0,
    ∃ᶠ a in atTop, ∃ᶠ t in atTop, StableAt g k α R (L (φ a)) P Q Z i (ψ t) o ε δ

lemma incompatible {l δ : ℝ} (p : 0 < edgeScale α R P Q i t o)
    (h : jumpsAt g k α R l P Q Z i t o u C)
    (a : StableAt g k α R l P Q Z i t o u δ)
    (y : C ≤ (edgeScale α R P Q i t o:ℝ)*δ) : False := by
  obtain ⟨x,z⟩ := a
  obtain ⟨V,b,_,e⟩ := h x
  rw [mul_assoc] at b
  have j := le_of_mul_le_mul_left (b.trans y)
    (show (0:ℝ) < edgeScale α R P Q i t o by positivity)
  exact (z V j).not_ge e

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
