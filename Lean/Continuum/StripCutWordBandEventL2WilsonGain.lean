import StripCutWordBandEventL2Supremum
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
/-! The least-squares objective for compact observations and the exact difference from the information. -/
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
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]

def gain (ρ : Measure X) (ν : SignedMeasure X) (f : C(X,ℝ)) :=
  2 * score ρ (ν.rnDeriv ρ) f - information ρ f

lemma integrable_test [IsFiniteMeasure ρ] (f : C(X,ℝ)) : Integrable f ρ :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (.of_forall f.norm_coe_le_norm)

lemma square_int [IsFiniteMeasure ρ] (f : C(X,ℝ)) :
    Integrable (fun x => f x ^ 2) ρ := integrable_test (f ^ 2)

lemma test_int (ν : SignedMeasure X) (ρ : Measure X) (f : C(X,ℝ)) :
    Integrable (fun x => f x * ν.rnDeriv ρ x) ρ :=
  (SignedMeasure.integrable_rnDeriv ν ρ).bdd_smul ‖f‖
    f.continuous.aestronglyMeasurable (.of_forall f.norm_coe_le_norm)

lemma square_error (e : Valid ρ ν) (f : C(X,ℝ)) :
    value ρ ν - gain ρ ν f = ∫ x, (ν.rnDeriv ρ x - f x)^2 ∂ρ := by
  letI := e.prob
  have h := quadratic (square_int f) e.finite (test_int ν ρ f) (-1)
  have q : (fun x => -1*f x+ν.rnDeriv ρ x) = fun x => ν.rnDeriv ρ x-f x := by
    funext x
    ring
  rw [q] at h
  change _ = information ρ (fun x => ν.rnDeriv ρ x-f x)
  rw [h,value,gain]
  ring

theorem gain_le (e : Valid ρ ν) (f : C(X,ℝ)) : gain ρ ν f ≤ value ρ ν :=
  sub_nonneg.mp ((square_error e f).symm ▸ integral_nonneg fun _ => sq_nonneg _)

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
