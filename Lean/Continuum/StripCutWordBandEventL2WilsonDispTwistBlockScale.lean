import StripCutWordBandEventL2WilsonDispTwistBlockEntropy
/-! Consequences for local second moments and positive tails at an exponential threshold. -/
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
variable {μ ν : Measure X} {S : Set X} {f : X → ℝ} {u r s : ℝ} {M : ℕ}

theorem Separated.square (h : Separated μ ν S u r M) {b : ℝ} (p : 0 ≤ b)
    (q : (ν.real S)^2 ≤ μ.real S * b) :
    exp ((M:ℝ)*r) * u^2 ≤ b := by
  calc
    _ ≤ exp ((M:ℝ)*r) * (μ.real S * b) := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ h.amp.le h.big 2).trans q) (exp_pos _).le
    _ ≤ b := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h.small p).trans_eq (one_mul b)

def threshold (u r : ℝ) (M : ℕ) := u * exp ((M:ℝ)*r)/2

theorem Separated.tail_mass [IsFiniteMeasure μ] (h : Separated μ ν S u r M)
    (d : Conditional.Comparison μ ν f) :
    u/2 ≤ ν.real (S ∩ Conditional.high f (threshold u r M)) := by
  have q : 0 < threshold u r M := half_pos (mul_pos h.amp (exp_pos _))
  have e := d.excess h.meas q.le
  have b := mul_le_mul_of_nonneg_left h.small h.amp.le
  simp only [threshold] at e ⊢
  linarith only [e,b,h.big]

theorem Separated.push {q : X → Y} {V : Set Y} (h : Separated μ ν (q ⁻¹' V) u r M)
    (a : Measurable q) (b : MeasurableSet V) :
    Separated (μ.map q) (ν.map q) V u r M := by
  refine ⟨b,h.amp,?_,?_⟩
  · rw [Measure.real,Measure.map_apply a b]
    exact h.big
  · rw [Measure.real,Measure.map_apply a b]
    exact h.small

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
