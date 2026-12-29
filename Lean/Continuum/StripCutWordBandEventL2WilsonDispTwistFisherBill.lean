import StripCutWordBandEventL2WilsonDispTwistFisherUnivariate
import StripCutWordBandEventL2WilsonDispTwistFisherOriginal
/-! A linear lower bound on every scalar envelope for the selected strip. -/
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

variable {A m l : ℕ} {x : Plane.Base (dim 1 A A)} {o : Fin 2}
variable {u : ℝ} {V : SU}

def Affordable (β : ℝ) (k : ℤ) (A m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2)
    (d : ℕ) (D : ℝ) :=
  let q := halfTrace ∘ basedStrip x o d
  let ρ := Conditional.marginal β 0 m l q
  ∃ r E : ℝ → ℝ, Resolves β k m l q r ∧ Cover ρ r E ∧ (∫ z, E z ∂ρ) ≤ D

theorem price {D : ℝ} (g : 0 ≤ β) (h : Outcome β k A m l x o d n u C)
    (f : Affordable β k A m l x o d D) : rate u C * n / 2 ≤ D := by
  obtain ⟨_,_,_,_,y⟩ := h
  obtain ⟨r,E,j,b,e⟩ := f
  have c := (based_cont x o d).measurable
  have w := y _ (radial_lift g c (based x o d) j)
  have m : Conditional.marginal β 0 m l (halfTrace ∘ basedStrip x o d) =
      (Conditional.marginal β 0 m l (basedStrip x o d)).map halfTrace :=
    (Measure.map_map continuous_half.measurable c).symm
  rw [m] at b e
  exact (w.lower j.2 j.1.meas b).trans e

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
