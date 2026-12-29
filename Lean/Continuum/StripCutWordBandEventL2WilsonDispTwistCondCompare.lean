import StripCutWordBandEventL2WilsonDispTwistCondObserve
import StripCutWordBandEventL2WilsonDispTwistCondTail
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
/-! Marginal comparison, sharp event cost and a lower bound on the likelihood tail. -/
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


structure Comparison (μ ν : Measure Y) (r : Y → ℝ) : Prop where
  meas : Measurable r
  mem : MemLp r 2 μ
  event : ∀ {S}, MeasurableSet S → (∫ y in S, r y ∂μ) = ν.real S

variable {μ ν : Measure Y} {r : Y → ℝ} {S : Set Y}

variable [IsFiniteMeasure μ]

lemma Comparison.nn (d : Comparison μ ν r) : 0 ≤ᵐ[μ] r := by
  refine ae_nonneg_of_forall_setIntegral_nonneg (d.mem.integrable (by norm_num)) ?_
  intro S h _
  rw [d.event h]
  exact measureReal_nonneg

theorem Comparison.square (d : Comparison μ ν r) (s : MeasurableSet S) :
    (ν.real S)^2 ≤ μ.real S * power μ r S := by
  rw [← d.event s]
  exact lower d.mem S

theorem Comparison.loss (d : Comparison μ ν r) (s : MeasurableSet S) (p : 0 < μ.real S) :
    μ.real S * power μ r S = (ν.real S)^2 +
      μ.real S * power μ (fun y => r y - ν.real S / μ.real S) S := by
  rw [← d.event s]
  exact deficit d.mem p

theorem Comparison.excess (d : Comparison μ ν r) (s : MeasurableSet S) {b : ℝ} (p : 0 ≤ b) :
    ν.real S ≤ b * μ.real S + ν.real (S ∩ high r b) := by
  rw [← d.event s,← d.event (s.inter (high_meas d.meas b))]
  exact tail d.meas (d.mem.integrable (by norm_num)) S p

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
