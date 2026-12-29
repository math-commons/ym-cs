import StripCutWordBandEventL2WilsonDispTwistCondSufficient
/-! Projection onto the holonomy or onto its trace gives the same random variable under the Wilson reference. -/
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

variable {A B : ℕ} {q : SliceSpace A B → SU} {x : Plane.Base (dim 1 A B)}

theorem trace_exact (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (h : Measurable q) (b : Based x q) :
    ratioAt β k (halfTrace ∘ readout m n q) =ᵐ[pureLaw (box A B m n) β]
      ratioAt β k (readout m n q) := by
  obtain ⟨r,d,y⟩ := density_exists p k m n h
  obtain ⟨s,e,z⟩ := density_exists p k m n (continuous_half.measurable.comp h)
  letI := law_probability p 0 A B m n
  letI : IsFiniteMeasure (marginal β 0 m n q) := by unfold marginal; infer_instance
  have f (j : ℤ) : marginal β j m n (halfTrace ∘ q) =
      (marginal β j m n q).map halfTrace := (Measure.map_map continuous_half.measurable h).symm
  rw [f,f] at e
  have t := sufficient (central p 0 m n h b) (central p k m n h b) d e
  rw [reference p m n h] at t
  change ratioAt β k (readout m n (halfTrace ∘ q)) =ᵐ[_] _
  rw [y,z]
  exact ae_of_ae_map (readout_meas m n h).aemeasurable t

theorem bill_exact (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (h : Measurable q) (b : Based x q)
    (T : Set ℝ) :
    bill β k (halfTrace ∘ readout m n q) T = bill β k (readout m n q) (halfTrace ⁻¹' T) := by
  exact integral_congr_ae (ae_restrict_of_ae
    ((trace_exact p k m n h b).mono fun _ e => congrArg (· ^ 2) e))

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
