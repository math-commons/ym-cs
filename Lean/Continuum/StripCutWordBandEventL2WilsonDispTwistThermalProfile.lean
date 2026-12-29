import StripCutWordBandEventL2WilsonDispTwistThermalLaw
import StripCutWordBandEventL2WilsonDispTwistThermalExists
/-! Rotated positive profiles give a common observable for all finite gates and the signed limit. -/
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
open Matrix
open scoped Matrix.Norms.Operator
attribute [local instance] YMCS.Torus.Bridge.Strip.mENorm
variable [Fintype I] {O : Bridge.Open (SliceSpace A B) (Line (dim 1 A B)) J (upright (dim 1 A B))}
  (T : Gate O I)

variable {q : SliceSpace A B → SU}

def mask (b : Measurable q) (n : ℕ) (Q : SU) : SliceTest A B :=
  ⟨fun X => profile n (Q*q X),(profile_cont _).measurable.comp (measurable_const.mul b),
    fun _ => (exp_pos _).le, fun _ => profile_le _ _⟩

theorem mean_limit (g : 0 ≤ β) (k : ℤ) (m l : ℕ) (b : Measurable q) (n : ℕ) (Q : SU) :
    Tendsto (fun j => approxMark β k j (mask b n Q) m l) atTop
      (𝓝 (movedMean (Conditional.marginal β k m l q) n Q)) := by
  have w := marked_limit g k (mask b n Q) m l
  rw [on_slice g] at w
  have z : Continuous (fun G : SU => profile n (Q*G)) :=
    (profile_cont _).comp (continuous_const.mul continuous_id)
  rw [movedMean,Conditional.marginal,integral_map b.aemeasurable z.aestronglyMeasurable]
  exact w

theorem mask_eq (e : Encodes T β k j) (b : Measurable q) (m l n : ℕ) (Q : SU) :
    (∫ U, profile n (Q * Conditional.readout m l q U) * lift T m l U
      ∂prior (Conditional.box A B m l)) = approxMark β k j (mask b n Q) m l :=
  exact_mask T e (mask b n Q) m l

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
