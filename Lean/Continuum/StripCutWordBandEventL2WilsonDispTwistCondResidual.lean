import StripCutWordBandEventL2WilsonDispTwistCondObserve
/-! Exact localization and the loss under any further measurable observation. -/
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

variable {F : Field N → Y} {S : Set Y}

theorem split (β : ℝ) (k : ℤ) (h : Measurable F) (s : MeasurableSet S) :
    pairedCost β k (F ⁻¹' S) = bill β k F S +
      power (pureLaw N β) (realTilt β k - ratioAt β k F) (F ⁻¹' S) +
      power (pureLaw N β) (imagTilt β k) (F ⁻¹' S) := by
  rw [← paired_split β k (h s)]
  exact congrArg (· + power (pureLaw N β) (imagTilt β k) (F ⁻¹' S))
    (orthogonal h.comap_le (real_mem N β k) (visible F s))

theorem bill_le (β : ℝ) (k : ℤ) (h : Measurable F) (s : MeasurableSet S) :
    bill β k F S ≤ pairedCost β k (F ⁻¹' S) := by
  rw [split β k h s]
  exact (le_add_of_nonneg_right (power_nn _ _ _)).trans (le_add_of_nonneg_right (power_nn _ _ _))

theorem refine_bill (β : ℝ) (k : ℤ) (h : Measurable F) {q : Y → X}
    (l : Measurable q) {T : Set X} (s : MeasurableSet T) :
    bill β k F (q ⁻¹' T) = bill β k (q ∘ F) T +
      power (pureLaw N β) (ratioAt β k F - ratioAt β k (q ∘ F)) ((q ∘ F) ⁻¹' T) := by
  have e : info (q ∘ F) ≤ info F := by
    rintro _ ⟨V,v,rfl⟩
    exact ⟨q ⁻¹' V,l v,rfl⟩
  exact nested e h.comap_le (real_mem N β k) (visible (q ∘ F) s)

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
