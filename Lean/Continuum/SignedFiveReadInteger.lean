import SignedFiveOneRatio
/-! The least possible bound on the scalar rank is determined uniquely. -/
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
theorem read_minimum (p : 0 < τ) (c : Candidate 1 k P) (w : 1 < o.val)
    (t₀ : 0 < θ) (b₀ : θ < 1) (f : finiteRank P r) :
    ∃ d : ℕ, 0 < d ∧ d ≤ r ∧ cubeApproaches k o p θ ((d:ℝ)^7) ∧
      ∀ m : ℕ, finiteRank P m ↔ d ≤ m := by
  obtain ⟨s,h,z,d,μ,i,l,b,a,v⟩ := f
  have val (m : ℕ) (j : d ≤ m) : finiteRank P m :=
    ⟨s,h,z,d,μ,i,j,b,a,v⟩
  have u : cubeApproaches k o p θ ((d:ℝ)^7) := by
    intro ε e
    have j := half_pos e
    filter_upwards [eventually_gt_atTop (0:ℝ),Metric.tendsto_nhds.mp
      (ratio_large h i a) _ j] with L x₀ y₀
    filter_upwards [Metric.tendsto_nhds.mp (ratio_limit p c w t₀ b₀ x₀) _ j] with n t
    rw [← Real.dist_eq]
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add t y₀).trans_eq (add_halves _))
  refine ⟨d,i,l,u,fun m => ⟨fun g => ?_,val m⟩⟩
  obtain ⟨j,_,y₀,g₀⟩ := read_band p c w t₀ b₀ g
  by_contra! o₀
  have e : (j:ℝ) < d := by exact_mod_cast y₀.trans_lt o₀
  exact (pow_lt_pow_left₀ e (by positivity) (by decide : (7:ℕ) ≠ 0)).ne (unique_read p g₀ u)

end YMCS.Marked.Shell.LocalPhase
end
