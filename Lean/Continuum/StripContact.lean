import StripOperator
/-! A positive time margin removes any contact mass. The proof compares the same subsequence before and after the time shift. -/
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
variable {ν ρ : FiniteMeasure Heat} {τ : ℝ}

lemma physical_continuity (ν : FiniteMeasure Heat) (a : 0 ≤ τ) :
    Tendsto (fun s => physical ν (s+τ)) (𝓝[>] (0:ℝ)) (𝓝 (physical ν τ)) := by
  unfold physical
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1:ℝ))
  · exact .of_forall fun _ => by fun_prop
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (spectral_laplace ν).domination (add_nonneg (le_of_lt hs) a)
  · exact integrable_const _
  filter_upwards with x
  have t : Continuous (fun s : ℝ => exp (-(s+τ)*x)) := by fun_prop
  simpa using (t.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto

lemma physical_right (ν : FiniteMeasure Heat) :
    Tendsto (heatMoment ν) (𝓝[>] (0:ℝ)) (𝓝 (physical ν 0)) := by
  refine (physical_continuity ν le_rfl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [add_zero,positive_time ν hs]

theorem no_contact (p : 0 < τ)
    (a : ∀ s : ℝ, 0 ≤ s → heatMoment ν s = heatMoment ρ (s+τ)) :
    (ν : Measure Heat).real aliveᶜ = 0 ∧ Laplace (spectral ν : Measure ℝ) (heatMoment ν) := by
  have l : Tendsto (heatMoment ν) (𝓝[>] (0:ℝ)) (𝓝 (physical ρ τ)) := by
    refine (physical_continuity ρ p.le).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have q : 0 < s := hs
    rw [a s q.le,positive_time ρ (add_pos q p)]
  have u := tendsto_nhds_unique (physical_right ν) l
  have v : heatMoment ν 0 = physical ν 0 := by rw [a 0 le_rfl,zero_add,positive_time ρ p,u]
  refine ⟨by linarith only [v,mass_contact ν],(spectral_laplace ν).positive,?_⟩
  intro s hs
  rcases hs.eq_or_lt with e|q
  · subst s; exact v
  exact positive_time ν q

end Strip

end Exterior
end YMCS.Five
end
