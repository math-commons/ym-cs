import StripCutWordBandEventL2WilsonDispTwistThermalExact
import StripCutWordBandEventL2WilsonDispTwistThermalDetect
/-! The normalized signed weight is positive after integrating the complementary links at every prescribed slice. -/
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
namespace Thermal
open Conditional Block Fisher
variable {k : ℤ}

variable {A B l : ℕ}
variable {F : Space A B m l → ℝ}

theorem exact_nonnegative (g : 0 ≤ β) (k : ℤ) (m l : ℕ) (X : SliceSpace A B) :
    0 ≤ exactSlice β k A B m l X := by
  refine detect m l (exact_cont _ _ _ _ _ _) ?_ X
  intro f
  have h := canonical_eval β k m l f
  rw [on_slice g] at h
  exact (integral_nonneg f.pos).trans_eq h.symm

theorem canonical_ok (g : 0 ≤ β) (k : ℤ) (A B m l : ℕ) :
    DensityOK (canonical β k A B m l) := by
  refine ⟨(canonical_cont _ _ _ _ _ _).measurable,
    fun U => exact_nonnegative g k m l (atSlice A B m l U),?_⟩
  letI := law_probability g k A B m l
  have h := canonical_eval β k m l (.empty : SliceTest A B)
  rw [on_slice g] at h
  simpa [Mask.empty] using h

end Thermal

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
