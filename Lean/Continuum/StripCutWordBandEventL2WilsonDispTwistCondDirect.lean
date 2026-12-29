import StripCutWordBandEventL2WilsonDispTwistCondFieldTail
/-! The same cap also forces a positive tail of the original signed real tilt on spacetime. -/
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

theorem bare_tail (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (hq : Measurable q)
    {S : Set Y} {u H : ℝ} (e : Rare (marginal β 0 m n q) (marginal β k m n q) S u H) :
    u/2 ≤ (∫ x in (readout m n q ⁻¹' S) ∩ high (realTilt β k) (cutoff u H),
      realTilt β k x ∂pureLaw (box A B m n) β) := by
  have h : 0 ≤ cutoff u H := div_nonneg (mul_nonneg e.scale (sq_nonneg _))
    (mul_nonneg (by norm_num) haarCost_pos.le)
  have t := tail (f:=realTilt β k) (Complex.continuous_re.comp
    (tilt_cont (box A B m n) β k)).measurable
    ((real_mem (box A B m n) β k).integrable (by norm_num)) (readout m n q ⁻¹' S) h
  have f := e.mass
  rw [marginal,Measure.real,Measure.map_apply hq e.meas] at f
  have v := e.level
  rw [reference p m n hq,Measure.real,Measure.map_apply (readout_meas m n hq) e.meas] at v
  have a := tilted_slice p k m n (hq e.meas)
  have j : u ≤ ∫ x in readout m n q ⁻¹' S, realTilt β k x ∂pureLaw (box A B m n) β :=
    f.trans a.ge
  unfold Measure.real at t
  linarith only [j,t,v]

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
