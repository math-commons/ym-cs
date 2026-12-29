import StripCutWordBandEventL2WilsonDispTwistFisherLocal
import StripCutWordBandEventL2WilsonDispTwistFisherSharpen
/-! A conclusion for the actual based loop laws, independent of the choice of nonnegative version. -/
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
namespace Fisher
open Conditional Block
variable {k : ℤ}

variable {A B l : ℕ} {q : SliceSpace A B → SU} {r : SU → ℝ}
variable {p : ℕ → Site (Conditional.box A B m l) × Axis} {V : SU}

variable {u : ℝ} {a : Axis}

structure Reading (μ ν : Measure SU) (Q : SU) (u : ℝ) : Prop where
  test : ∀ r : SU → ℝ, Conditional.Comparison μ ν r → (∀ G, 0 ≤ r G) →
    u/2 ≤ ν.real (dip r Q) ∧ u/8 ≤ down μ r Q + down μ r Q⁻¹

lemma result (g : 0 ≤ β) (b : Measurable q) (s : Straight p d a)
    (w : mobile p d (Conditional.readout m l q)) (e : Block.priceAt β d V ≤ 1/2)
    (z : Signal (Conditional.marginal β k m l q) d n u C V) :
    Reading (Conditional.marginal β 0 m l q) (Conditional.marginal β k m l q) (V^d) u := by
  letI := law_probability g 0 A B m l
  haveI : IsFiniteMeasure (Conditional.marginal β 0 m l q) := by unfold Conditional.marginal; infer_instance
  constructor
  intro r h t
  have f := z.fall (as_model g b ⟨h,t⟩) s (readout_meas m l b) w g e
  rw [projected g b h w] at f
  exact ⟨f,by linarith only [f,score h t (V^d)]⟩

end Fisher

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
