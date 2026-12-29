import TorusStressBand
/-! Both secants converge, including under arbitrarily slowly growing list sizes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}
variable {N : ι → ℕ} {H : ι → ℝ}

lemma match_limit {X Y : ι → ℝ} (m : Tendsto M l (𝓝 z))
    (r : Tendsto Y l (𝓝 0)) (d : ∀ i, |X i - M i| ≤ Y i) : Tendsto X l (𝓝 z) := by
  apply (same_reading m).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [r.eventually (gt_mem_nhds e)] with i a
  rw [Real.dist_eq,sub_zero]
  exact (d i).trans_lt a

theorem MeanLimit.optimal (w : MeanLimit l B z) (m : Tendsto M l (𝓝 z))
    (r : Tendsto N l atTop) :
    Agrees l B (fun i => band (B i) (M i) (N i)) z := by
  have g := w.loss m r
  refine ⟨fun i => ⟨band_pos _ _ _,band_lt _ _ _⟩,?_,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
      (fun _ => (band_pos _ _ _).le) (fun i => ?_)
    unfold Stress.loss band
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
  · refine match_limit m g fun i => ?_
    unfold Stress.loss band
    exact le_trans (le_add_of_nonneg_left (span_pos _).le)
      (le_add_of_nonneg_right (abs_nonneg _))
  refine match_limit m g fun i => ?_
  unfold Stress.loss band
  exact le_add_of_nonneg_left (add_nonneg (span_pos _).le (abs_nonneg _))

lemma Agrees.ends (b : Agrees l B H z) :
    Tendsto (fun i => 1-H i) l (𝓝 1) ∧ Tendsto (fun i => 1+H i) l (𝓝 1) :=
  ⟨by simpa using b.2.1.const_sub 1,by simpa using b.2.1.const_add 1⟩

end YMCS.Marked.Stress
end
