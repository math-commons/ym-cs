import StripCutWordBandEventL2WilsonDispTwistCondTilt
/-! Identification of the actual charged marginal as the conditional mean of the real tilt against the pure Wilson probability. -/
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

variable {A B : ℕ}
abbrev box (A B m n : ℕ) := dim (size 0 (m+1) (n+1)) A B
def atSlice (A B m n : ℕ) (U : Field (box A B m n)) : SliceSpace A B :=
  Plane.links (N:=box A B m n) (stamp A B m n) U (level m n)

lemma slice_cont (A B m n : ℕ) : Continuous (atSlice A B m n) :=
  slice_map_cont (stamp A B m n) (level m n)

theorem pure_event (β : ℝ) {S : Set (Field N)} (h : MeasurableSet S) :
    (pureLaw N β).real S = testCharge β 0 S := by
  have t := pure_integral β h (fun _ => 1)
  rw [setIntegral_const,smul_eq_mul,mul_one] at t
  simp only [weight,mul_one,integral_div] at t
  exact t.trans ((div_eq_iff (norm_pos N β).ne').mpr (local_zero β S).symm)

theorem pure_slice (p : 0 ≤ β) (m n : ℕ) {S : Set (SliceSpace A B)} (h : MeasurableSet S) :
    (pureLaw (box A B m n) β).real (atSlice A B m n ⁻¹' S) = (law β 0 A B m n).real S :=
  (pure_event β ((slice_cont _ _ _ _).measurable h)).trans (lift_event p 0 m n h).symm

theorem tilted_slice (p : 0 ≤ β) (k : ℤ) (m n : ℕ) {S : Set (SliceSpace A B)} (h : MeasurableSet S) :
    (∫ U in atSlice A B m n ⁻¹' S, realTilt β k U ∂pureLaw (box A B m n) β) =
      (law β k A B m n).real S :=
  (event_tilt β k ((slice_cont _ _ _ _).measurable h)).trans (lift_event p k m n h).symm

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
