import StripCutWordBandEventL2WilsonDispTwistFisherBill
/-! One sublinear scalar envelope along cofinal cutoffs would force the half-unit answer. -/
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

def CheapAt (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R l : ℝ) (P Q Z : ℕ → ℝ)
    (i t : ℕ) (o : Fin 2) (ε : ℝ) :=
  ∃ x : Plane.Base (spatialShape α R l t),
    Affordable (Torus.beta g (α t)) k (ticksAt α R l t)
      (leftTime α R l t) (rightTime α R t) x o (2^Conditional.index α R (Z i) t)
      (ε * edgeScale α R P Q i t o)

def Sublinear (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ) (ψ φ : ℕ → ℕ) :=
  ∀ i, ∃ o, 0 < Spatial.width P Q i o ∧ ∀ ε : ℝ, 0 < ε →
    ∃ᶠ a in atTop, ∃ᶠ t in atTop,
      CheapAt g k α R (L (φ a)) P Q Z i (ψ t) o ε

theorem exclude (w : Scales α R g L ψ φ)
    (s : Sublinear g k α R L P Q Z ψ φ) : ¬ Necessary g k α R L P Q Z ψ φ := by
  rintro ⟨i,u,C,p,q,h⟩
  obtain ⟨o,v,k₀⟩ := s i
  have b : 0 < rate u C := by unfold rate; positivity
  obtain ⟨a,e,j⟩ := ((k₀ (rate u C / 4) (by positivity)).and_eventually (h o v)).exists
  obtain ⟨t,⟨x,f⟩,m,z⟩ := (e.and_eventually (j.and
    ((edge_top w v).eventually (eventually_gt_atTop 0)))).exists
  have y := Fisher.price (w.beta t) (m x) f
  linarith only [y,mul_pos b (show (0:ℝ) < edgeScale α R P Q i (ψ t) o from z)]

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
