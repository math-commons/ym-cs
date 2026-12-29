import LevelNoiseProject
/-!
# The measurable mismatch event and its exact Wilson price
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}

open YMCS.Contour Slice Cells Prediction Forest
open scoped ENNReal
namespace Noise
variable {t ρ : ℝ}


def failure (M : Shape) (ρ : ℝ) := {Z : Field M | ∃ e, ρ < defect (Z e)}

lemma failure_meas (M : Shape) (ρ : ℝ) : MeasurableSet (failure M ρ) := by
  simp only [failure,Set.setOf_exists]
  exact MeasurableSet.iUnion fun e =>
    measurableSet_lt measurable_const (defect_continuous.comp (continuous_apply e)).measurable

theorem spikes (M : Shape) (ρ : ℝ) (h : 0 ≤ t) :
    (law M t).real (failure M ρ) ≤ noiseCost M t ρ := by
  let U : Field (fine 1 M) := 1
  let W := failure M ρ
  let f : Field M → ℝ := fun V => W.indicator 1 (V * (Vacuum.predict 1 M U)⁻¹)
  have v : (law M t).real W = ∫ Z, f (emit 1 M (U,Z)) ∂law M t := by
    rw [← integral_indicator_one (failure_meas M ρ)]
    simp [f,W,emit]
  rw [v,draw t U,← spikes_avg t ρ U]
  refine integral_mono_of_nonneg (ae_of_all _ fun V => ?_) (spikes_int t ρ U)
    (ae_of_all _ fun V => ?_)
  · exact mul_nonneg (Cut.kernel_nn t U V)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  dsimp only [f]
  by_cases u : V * (Vacuum.predict 1 M U)⁻¹ ∈ W
  · rw [Set.indicator_of_mem u,Pi.one_apply,smul_eq_mul,mul_one]
    obtain ⟨e,a⟩ := u
    exact spikes_pay h U V e a
  rw [Set.indicator_of_notMem u,smul_zero]
  exact sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (Cut.kernel_nn _ _ _) (exp_pos _).le) (exp_pos _).le

end Noise

#print axioms Noise.failure_meas
#print axioms Noise.spikes

end YMCS.Level
