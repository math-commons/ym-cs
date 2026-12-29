import StripCutWordBandEventL2WilsonDispTwistCondPhase
import StripCutWordBandEventL2WilsonDispTwistCondOrthogonal
import StripCutWordBandEventL2WilsonDispTwistCondOptimal
import Mathlib.MeasureTheory.Function.FactorsThrough
/-! The normalized real determinant seen through one observable. -/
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

abbrev info (F : Field N → Y) := MeasurableSpace.comap F ‹MeasurableSpace Y›

def ratioAt (β : ℝ) (k : ℤ) (F : Field N → Y) :=
  (pureLaw N β)[realTilt β k | info F]

def bill (β : ℝ) (k : ℤ) (F : Field N → Y) (S : Set Y) :=
  power (pureLaw N β) (ratioAt β k F) (F ⁻¹' S)

lemma bill_nn (β : ℝ) (k : ℤ) (F : Field N → Y) (S : Set Y) : 0 ≤ bill β k F S :=
  power_nn _ _ _

lemma visible (F : Field N → Y) (s : MeasurableSet S) : MeasurableSet[info F] (F ⁻¹' S) :=
  ⟨S,s,rfl⟩

lemma ratio_mem (β : ℝ) (k : ℤ) (F : Field N → Y) :
    MemLp (ratioAt β k F) 2 (pureLaw N β) :=
  (real_mem N β k).condExp (by norm_num)

theorem ratio_value (β : ℝ) (k : ℤ) (h : Measurable F) (s : MeasurableSet S) :
    (∫ x in F ⁻¹' S, ratioAt β k F x ∂pureLaw N β) =
      ∫ x in F ⁻¹' S, realTilt β k x ∂pureLaw N β :=
  setIntegral_condExp h.comap_le ((real_mem N β k).integrable (by norm_num)) (visible F s)

theorem factor (β : ℝ) (k : ℤ) (F : Field N → Y) :
    ∃ r : Y → ℝ, Measurable r ∧ ratioAt β k F = r ∘ F := by
  have t : StronglyMeasurable[info F] (ratioAt β k F) := stronglyMeasurable_condExp
  exact t.measurable.exists_eq_measurable_comp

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
