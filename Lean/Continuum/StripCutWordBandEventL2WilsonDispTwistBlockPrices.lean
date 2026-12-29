import StripCutWordBandEventL2WilsonDispTwistBlockScale
/-! An explicit group of necessary estimates for the likelihood, with both the observable and its lifted determinant. -/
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
variable {A B M : ℕ} {u r : ℝ} {q : SliceSpace A B → Y} {S : Set Y}

def relative (β : ℝ) (k : ℤ) (F : Field N → Y) :=
  entropy (pureLaw N β) (ratioAt β k F)

structure Costs (β : ℝ) (k : ℤ) (F : Field N → Y) (μ ν : Measure Y)
    (S : Set Y) (u r : ℝ) (M : ℕ) : Prop where
  kl : (M:ℝ)*r*u - 1 ≤ relative β k F
  projected : exp ((M:ℝ)*r) * u^2 ≤ bill β k F S
  paired : exp ((M:ℝ)*r) * u^2 ≤ pairedCost β k (F ⁻¹' S)
  tail : ∃ f, Conditional.Comparison μ ν f ∧ ratioAt β k F = f ∘ F ∧
    u/2 ≤ ν.real (S ∩ Conditional.high f (threshold u r M))

theorem prices (g : 0 ≤ β) (k : ℤ) (m n : ℕ) (a : Measurable q) (b : 0 ≤ r)
    (h : Separated (Conditional.marginal β 0 m n q) (Conditional.marginal β k m n q) S u r M) :
    Costs β k (Conditional.readout m n q) (Conditional.marginal β 0 m n q) (Conditional.marginal β k m n q)
      S u r M := by
  have l := h.square (bill_nn _ _ _ _) (Conditional.measured g k m n a h.meas)
  obtain ⟨f,d,e⟩ := density_exists g k m n a
  letI := law_probability g 0 A B m n
  letI : IsFiniteMeasure (Conditional.marginal β 0 m n q) := by
    unfold Conditional.marginal
    infer_instance
  refine ⟨?_,l,l.trans (bill_le β k (readout_meas m n a) h.meas),⟨f,d,e,h.tail_mass d⟩⟩
  have w := h.information b d
  have y : Measurable (fun x => phi (f x)) :=
    ((d.meas.mul d.meas.log).sub d.meas).add measurable_const
  rw [entropy,Conditional.reference g m n a,integral_map
    (readout_meas m n a).aemeasurable y.aestronglyMeasurable] at w
  rw [relative,e]
  exact w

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
