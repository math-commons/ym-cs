import StripCutWordBandEventL2WilsonDispTwistFisherAverage
import StripCutWordBandEventL2WilsonDispTwistFisherTests
/-! A constraint on any aligned square roots of the concrete full-slice determinant representative. -/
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

def spatialTilt (β : ℝ) (k : ℤ) (A m l : ℕ) (U : Field (Conditional.box A A m l)) :=
  max (ratioAt β k (atSlice A A m l) U) 0

lemma spatial_model (g : 0 ≤ β) (k : ℤ) (A m l : ℕ) (x : Plane.Base (dim 1 A A))
    (o : Fin 2) (d : ℕ) :
    Model β (spatialTilt β k A m l) (loopAt A m l x o d)
      (Conditional.marginal β k m l (basedStrip x o d)) := by
  obtain ⟨r,h,t⟩ := resolve g k m l (measurable_id (α:=SliceSpace A A))
  have e : r ∘ atSlice A A m l = spatialTilt β k A m l := funext t
  rw [← e]
  exact model g measurable_id h.1 h.2 (based_cont x o d).measurable

theorem canonical_lower {D : ℝ} (g : 0 ≤ β) (z : 2^j < A)
    (h : Outcome β k A m l x o (2^j) n u C)
    (e : AverageControl (liftWeight β (spatialTilt β k A m l))
      (rail A m l x o) (2^j) D) : rate u C * n ≤ D := by
  obtain ⟨_,_,_,f,_⟩ := h
  have w := spatial_model g k A m l x o (2^j)
  exact high_mean (f _ w).1 (route m l x o z).1.simple w.ok (by positivity) e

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
