import StripCutWordBandEventL2WilsonDispTwistCondGeometry
import StripCutWordBandEventL2WilsonDispTwistCondExact
/-! A tail lower bound for the projected determinant itself under the positive Wilson field law. -/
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
namespace Conditional
variable {k : ℤ}

variable {A B : ℕ} {q : SliceSpace A B → Y}

def projectedTail (β : ℝ) (k : ℤ) (F : Field N → Y) (b : ℝ) :=
  ∫ x in high (ratioAt β k F) b, ratioAt β k F x ∂pureLaw N β

theorem field_tail (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (hq : Measurable q)
    {S : Set Y} {u H : ℝ} (e : Rare (marginal β 0 m n q) (marginal β k m n q) S u H)
    {b : ℝ} (j : b ≤ cutoff u H) : u/2 ≤ projectedTail β k (readout m n q) b := by
  obtain ⟨r,d,t,l⟩ := (detect p k m n hq e).2
  letI := law_probability p k A B m n
  letI : IsFiniteMeasure (marginal β k m n q) := by unfold marginal; infer_instance
  have h : S ∩ high r (cutoff u H) ⊆ high r b := fun _ z => j.trans_lt z.2
  have v := l.trans (measureReal_mono h)
  rw [← d.event (high_meas d.meas b),reference p m n hq,
    setIntegral_map (high_meas d.meas b) d.meas.aestronglyMeasurable
      (readout_meas m n hq).aemeasurable] at v
  rw [projectedTail,t]
  exact v

end Conditional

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
