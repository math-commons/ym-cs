import SignedFiveModelTest
/-! If the weak tests succeed the same estimates eventually hold in the iterated physical limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
open Five.Exterior.LimitRank
variable {z A : ℝ}
theorem rank_strong (p : 0 < τ) (c : Candidate 1 k P) (w : 1 < o.val)
    (t₀ : 0 < θ) (b₀ : θ < 1) (f : finiteRank P r) : strongProbe k o p θ r := by
  obtain ⟨s,h,z,d,μ,i,l,_,e,_⟩ := f
  obtain ⟨a,b⟩ := large_five e
  intro ε u
  have j : Real.exp (Real.log (d:ℝ)) < (r:ℝ)+ε := by
    rw [Real.exp_log (by positivity)]
    exact (show (d:ℝ) ≤ r by exact_mod_cast l).trans_lt (lt_add_of_pos_right _ u)
  have t : Tendsto (fun v : ℝ => v / s) atTop atTop := tendsto_id.atTop_div_const h
  filter_upwards [eventually_gt_atTop (0:ℝ),(a.comp t).eventually (gt_mem_nhds u),
    (b.comp t).eventually (gt_mem_nhds j)] with v y₀ m n
  simp only [Function.comp_apply,div_mul_cancel₀ _ h.ne'] at m n
  have o₀ : Reliable k (activeRoute o p o.val θ) :=
    reliable_route o p (measured_grows o p (grid_unlimited w t₀)) k
  obtain ⟨l₁,l₂⟩ := sequence_limits o₀ y₀ c w t₀.le b₀
  have z₀ := rung_grid_limit w t₀.le b₀ (cell_live y₀ y₀ y₀)
  filter_upwards [z₀.eventually (o₀.product_event y₀),l₁.eventually (gt_mem_nhds m),
    l₂.eventually (gt_mem_nhds n)] with D g u₁ u₂
  exact (g ε ((r:ℝ)+ε) (by positivity)).mpr ⟨le_of_lt u₁,le_of_lt u₂⟩

theorem rank_probes (p : 0 < τ) (c : Candidate 1 k P) (w : 1 < o.val)
    (t₀ : 0 < θ) (b₀ : θ < 1) (j : 0 < r) :
    (finiteRank P r ↔ weakProbe k o p θ r) ∧
    (weakProbe k o p θ r ↔ strongProbe k o p θ r) := by
  have e : weakProbe k o p θ r → finiteRank P r :=
    fun f => (band_iff p c w t₀ b₀ j).mpr (weak_rank p f)
  have a := rank_strong (r := r) p c w t₀ b₀
  exact ⟨⟨fun h => strong_weak p (a h),e⟩,⟨fun f => a (e f),strong_weak p⟩⟩

end YMCS.Marked.Shell.LocalPhase
end
