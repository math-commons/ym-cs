import StripCutWordBandEventL2WilsonDispTwistFisherScore
/-! Any measurable observation of the slice retaining the based loop supplies a positive lift. -/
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

variable {A B l : ℕ} {q : SliceSpace A B → Y} {r : Y → ℝ}

def Resolves (β : ℝ) (k : ℤ) (m l : ℕ) (q : SliceSpace A B → Y) (r : Y → ℝ) :=
  Conditional.Comparison (Conditional.marginal β 0 m l q) (Conditional.marginal β k m l q) r ∧ ∀ y, 0 ≤ r y

theorem resolve (g : 0 ≤ β) (k : ℤ) (m l : ℕ) (b : Measurable q) :
    ∃ r : Y → ℝ, Resolves β k m l q r ∧
      (∀ U, r (Conditional.readout m l q U) = max (ratioAt β k (Conditional.readout m l q) U) 0) := by
  letI := law_probability g 0 A B m l
  haveI : IsFiniteMeasure (Conditional.marginal β 0 m l q) := by unfold Conditional.marginal; infer_instance
  obtain ⟨f,h,t⟩ := density_exists g k m l b
  exact ⟨_,⟨positive h,fun _ => le_max_right _ _⟩,by rw [t]; intro; rfl⟩

theorem whole (g : 0 ≤ β) (k : ℤ) (m l : ℕ) {q : SliceSpace A B → SU} (b : Measurable q) :
    ∃ r : SliceSpace A B → ℝ, Resolves β k m l id r ∧
    Model β (r ∘ atSlice A B m l) (Conditional.readout m l q) (Conditional.marginal β k m l q) := by
  obtain ⟨r,h,_⟩ := resolve g k m l (measurable_id (α:=SliceSpace A B))
  exact ⟨r,h,model g measurable_id h.1 h.2 b⟩

lemma as_model (g : 0 ≤ β) {q : SliceSpace A B → SU} (b : Measurable q) {r : SU → ℝ}
    (h : Resolves β k m l q r) :
    Model β (r ∘ Conditional.readout m l q) (Conditional.readout m l q) (Conditional.marginal β k m l q) :=
  model g b h.1 h.2 measurable_id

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
