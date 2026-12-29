import StripCutWordBandEventL2WilsonDispTwistBlockSigned
/-! Rotations of the one-slice transfer law are evaluated by continuous masks on the original field. -/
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

open Conditional
variable {L : Field N → SU} {p : ℕ → Site N × Axis} {a : Axis}
variable {A B : ℕ} {q : SliceSpace A B → SU} {V : SU}

theorem rotated_value (g : 0 ≤ β) (k : ℤ) (m l : ℕ) (b : Continuous q) (n : ℕ) (Q : SU) :
    movedMean ((law β k A B m l).map q) n Q =
      readProfile β k (Conditional.readout m l q) n Q := by
  have t : Continuous (fun z : SU => profile n (Q*z)) :=
    (profile_cont n).comp (continuous_const.mul continuous_id)
  have w : Continuous (fun X => profile n (Q*q X)) := t.comp b
  let f : SliceTest A B := ⟨_,w.measurable,fun _ => (exp_pos _).le,fun _ => profile_le n _⟩
  rw [movedMean,integral_map b.measurable.aemeasurable t.aestronglyMeasurable]
  exact spatial_value g k m l f w

theorem based_mean (μ : Measure (Links N)) (x : Plane.Base N) (o : Fin 2) (d n : ℕ) :
    response (μ.map (stripLoop x o d)) n = movedMean (μ.map (basedStrip x o d)) n 1 := by
  unfold movedMean response
  simp only [one_mul]
  rw [integral_map (strip_cont _ _ _).measurable.aemeasurable (profile_cont n).aestronglyMeasurable,
    integral_map (based_cont _ _ _).measurable.aemeasurable (profile_cont n).aestronglyMeasurable]
  simp only [profile,based_trace]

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
