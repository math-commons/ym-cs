import StripSelection
/-! Send the part of the limiting heat measure at x > 0 to E = -log x. Any possible contact mass at x = 0 contributes only at zero time. -/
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

open MeasureTheory
def alive : Set Heat := {x : Heat | 0 < (x:ℝ)}
def level (x : Heat) := -log (x:ℝ)

lemma live_meas : MeasurableSet alive :=
  measurableSet_lt measurable_const measurable_subtype_coe

lemma level_meas : Measurable level := by unfold level; fun_prop

lemma level_nn (x : Heat) : 0 ≤ level x :=
  neg_nonneg.mpr (log_nonpos x.2.1 x.2.2)

def spectral (ν : FiniteMeasure Heat) : FiniteMeasure ℝ :=
  ⟨Measure.map level ((ν : Measure Heat).restrict alive),by infer_instance⟩

def physical (ν : FiniteMeasure Heat) (s : ℝ) :=
  ∫ x, exp (-s*x) ∂(spectral ν : Measure ℝ)

lemma spectral_laplace (ν : FiniteMeasure Heat) :
    Laplace (spectral ν : Measure ℝ) (physical ν) := by
  refine ⟨?_,fun _ _ => rfl⟩
  change ∀ᵐ x ∂(Measure.map level ((ν : Measure Heat).restrict alive)), 0 ≤ x
  rw [ae_map_iff level_meas.aemeasurable measurableSet_Ici]
  exact .of_forall level_nn

theorem positive_time (ν : FiniteMeasure Heat) (p : 0 < s) :
    heatMoment ν s = physical ν s := by
  change (∫ x : Heat, (x:ℝ)^s ∂(ν : Measure Heat)) =
    ∫ x, exp (-s*x) ∂(Measure.map level ((ν : Measure Heat).restrict alive))
  rw [integral_map level_meas.aemeasurable (by fun_prop),
    ← integral_indicator live_meas]
  apply integral_congr_ae
  filter_upwards with x
  by_cases b : x ∈ alive
  · rw [Set.indicator_of_mem b]
    have e : 0 < (x:ℝ) := b
    rw [level,Real.rpow_def_of_pos e,neg_mul_neg,mul_comm]
  rw [Set.indicator_of_notMem b]
  have q : (x:ℝ) = 0 := le_antisymm (le_of_not_gt b) x.2.1
  rw [q,Real.zero_rpow p.ne']

theorem mass_contact (ν : FiniteMeasure Heat) :
    heatMoment ν 0 = physical ν 0 + (ν : Measure Heat).real aliveᶜ := by
  have d := (spectral_laplace ν).total
  have v : (spectral ν : Measure ℝ).real Set.univ = (ν : Measure Heat).real alive := by
    change (Measure.map level ((ν : Measure Heat).restrict alive)).real Set.univ = _
    simp only [measureReal_def,Measure.map_apply level_meas MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ]
  rw [d,v,heat_zero,measureReal_add_measureReal_compl live_meas]
  simp [measureReal_def,← FiniteMeasure.ennreal_mass]

end Strip

end Exterior
end YMCS.Five
end
