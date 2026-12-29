import StripCutWordBandEventL2WilsonDispTwistBlockCheck
/-! Two separately measurable contributions to a positive compensated defect. -/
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

def drift (β : ℝ) (k : ℤ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) (U : Field N) :=
  changeAt β k p d V U + changeAt β k p d V⁻¹ U

def negativePart (β : ℝ) (k : ℤ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) (U : Field N) :=
  slack β p d V U * max 0 (-realTilt β k U)

def test (L : Field N → SU) (n : ℕ) (f : Field N → ℝ) :=
  ∫ U, profile n (L U)*f U ∂prior N

lemma source_cont (β : ℝ) (k : ℤ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) :
    Continuous (drift β k p d V) ∧ Continuous (negativePart β k p d V) ∧
    Continuous (remaining β k p d V) := by
  have c : Continuous (realTilt (N:=N) β k) := Complex.continuous_re.comp (tilt_cont N β k)
  have w := Conditional.weight_cont N β
  have t (Q : SU) : Continuous (changeAt β k p d Q) :=
    (w.comp (bend_cont p Q d)).mul (c.sub (c.comp (bend_cont p Q d)))
  have l : Continuous (slack β p d V) :=
    ((w.comp (bend_cont p V d)).add (w.comp (bend_cont p V⁻¹ d))).sub (w.const_mul _)
  exact ⟨(t V).add (t V⁻¹),l.mul (continuous_const.max c.neg),
    ((t V).add (t V⁻¹)).sub (l.mul c)⟩

lemma test_int (c : Continuous L) (n : ℕ) {f : Field N → ℝ} (h : Continuous f) :
    Integrable (fun U => profile n (L U)*f U) (prior N) :=
  (((profile_cont n).comp c).mul h).integrable_of_hasCompactSupport (.of_compactSpace _)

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
