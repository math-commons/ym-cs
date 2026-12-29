import StripCutWordBandEventOptimizer
/-! A real integrable weight defines a signed slice marginal by pushforward. The integration variable can be the entire space-time field. -/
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

variable {μ : Measure Y} {proj : Y → X} {w : Y → ℝ}

def against (μ : Measure Y) (proj : Y → X) (w : Y → ℝ) (f : Mask X) :=
  ∫ y, f.f (proj y) * w y ∂μ

def pushed (μ : Measure Y) (proj : Y → X) (w : Y → ℝ) : SignedMeasure X :=
  (μ.withDensityᵥ w).map proj

lemma read_flag (e : Measurable proj) (p : Integrable w μ) (S : Set X) (h : MeasurableSet S) :
    against μ proj w (flag S h) = pushed μ proj w S := by
  rw [pushed,VectorMeasure.map_apply _ e h,withDensityᵥ_apply p (e h),
    ← integral_indicator (e h),against]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases u : proj y ∈ S <;> simp [flag,u]

lemma integral_mask (e : Measurable proj) (p : Integrable w μ) (f : Mask X) :
    Integrable (fun y => f.f (proj y) * w y) μ := by
  exact p.bdd_smul 1 (f.meas.comp e).aestronglyMeasurable
    (.of_forall fun y => by rw [Function.comp_apply,Real.norm_of_nonneg (f.pos _)]
                            exact f.hi _)

lemma norm_mask (e : Measurable proj) (p : Integrable w μ) (f : Mask X) :
    |against μ proj w f| ≤ ∫ y, ‖w y‖ ∂μ := by
  rw [← Real.norm_eq_abs,against]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integral_mask e p f).norm p.norm fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (f.pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (f.hi _)

theorem push_represents (e : Measurable proj) (p : Integrable w μ) :
    Represents (against μ proj w) (pushed μ proj w) := by
  refine ⟨?_,⟨_,norm_mask e p⟩,read_flag e p⟩
  intro f b g h
  rw [against,against,against,← integral_const_mul,
    ← integral_add (integral_mask e p b) (integral_mask e p g)]
  exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [← mul_assoc,h,add_mul])

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
