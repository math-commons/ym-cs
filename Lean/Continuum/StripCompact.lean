import StripWitness
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! Compactify the intermediate energies by x = exp(-E). The endpoint x = 0 is kept until passing to strictly positive times. -/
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
open scoped NNReal ENNReal
variable {A : ℕ × ℕ → ℝ} {E : ℕ → ℝ}

abbrev Heat := Set.Icc (0:ℝ) 1

def heatMoment (ν : FiniteMeasure Heat) (s : ℝ) :=
  ∫ x : Heat, (x:ℝ)^s ∂(ν : Measure Heat)

lemma heat_continuity {ν : FiniteMeasure Heat} {U : ℕ → FiniteMeasure Heat}
    (p : 0 ≤ s) (l : Tendsto U atTop (𝓝 ν)) :
    Tendsto (fun n => heatMoment (U n) s) atTop (𝓝 (heatMoment ν s)) := by
  let f : C(Heat,ℝ) := ⟨fun x => (x:ℝ)^s,(Real.continuous_rpow_const p).comp continuous_subtype_val⟩
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp l)
    (BoundedContinuousFunction.mkOfCompact f)

lemma heat_compact (U : ℕ → FiniteMeasure Heat) (M : ℝ≥0)
    (a : ∀ᶠ n in atTop, (U n).mass ≤ M) :
    ∃ (ν : FiniteMeasure Heat) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (U ∘ φ) atTop (𝓝 ν) := by
  let V (n : ℕ) := ((U n).mass,(U n).normalize)
  have k : IsCompact (Set.Icc (0:ℝ≥0) M ×ˢ (Set.univ : Set (ProbabilityMeasure Heat))) :=
    isCompact_Icc.prod isCompact_univ
  have b : ∀ᶠ n in atTop, V n ∈ Set.Icc (0:ℝ≥0) M ×ˢ (Set.univ : Set (ProbabilityMeasure Heat)) :=
    a.mono fun n h => ⟨⟨bot_le,h⟩,Set.mem_univ _⟩
  obtain ⟨v,_,φ,i,l⟩ := k.tendsto_subseq' b.frequently
  have p := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp ((continuous_snd.tendsto v).comp l)
  refine ⟨v.1 • v.2.toFiniteMeasure,φ,i,?_⟩
  exact (((continuous_fst.tendsto v).comp l).smul p).congr fun n => (U (φ n)).self_eq_mass_smul_normalize.symm

end Strip

end Exterior
end YMCS.Five
end
