import StripCutWordBandEventL2WilsonDispTwistBlockNecessary
/-! A bounded entropy per strip, for even one admissible row cofinally, forces the scalar answer. -/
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

def Economical (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R l : ℝ) (P Q Z : ℕ → ℝ)
    (i t : ℕ) (o : Fin 2) (C : ℝ) :=
  ∃ (x : Plane.Base (spatialShape α R l t)) (M : ℕ), 0 < M ∧ M < ticksAt α R l t ∧
    relative (Torus.beta g (α t)) k (Conditional.readout (leftTime α R l t) (rightTime α R t)
      (signal α R l P Q Z i t o x M)) ≤ (M:ℝ)*C

def LinearEntropy (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) :=
  ∀ i, ∃ o, 0 < Spatial.width P Q i o ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ a in atTop, ∃ᶠ t in atTop,
    Economical g k α R (L (φ a)) P Q Z i (ψ t) o C

theorem obstruction (q : LinearEntropy g k α R L P Q Z ψ φ) :
    ¬ Departure g k α R L P Q Z ψ φ := by
  rintro ⟨i,u,p,h⟩
  obtain ⟨o,v,C,b,y⟩ := q i
  let r := (C+2)/u
  have j := h o v r (by unfold r; positivity)
  obtain ⟨_,l,f⟩ := (y.and_eventually j).exists
  obtain ⟨_,⟨x,M,z,w,e⟩,_,m⟩ := (l.and_eventually f).exists
  have t := (m x M z w).kl.trans e
  rw [mul_assoc,show r*u = C+2 from div_mul_cancel₀ _ p.ne'] at t
  have a : 1 ≤ (M:ℝ) := by exact_mod_cast z
  linarith only [t,a]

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
