import SignedFiveCubeReadout
/-! The scalar rank can be measured by one ratio once a band has been certified. -/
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
def cubeApproaches (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ u : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ᶠ i in atTop, |cubeRatio k o p θ s i - u| < ε

theorem read_band (p : 0 < τ) (c : Candidate 1 k P) (w : 1 < o.val)
    (t₀ : 0 < θ) (b₀ : θ < 1) (f : finiteRank P r) :
    ∃ d : ℕ, 0 < d ∧ d ≤ r ∧ cubeApproaches k o p θ ((d:ℝ)^7) := by
  obtain ⟨s,h,z,d,μ,i,l,_,a,_⟩ := f
  refine ⟨d,i,l,fun ε e => ?_⟩
  have j := half_pos e
  filter_upwards [eventually_gt_atTop (0:ℝ),Metric.tendsto_nhds.mp
    (ratio_large h i a) _ j] with L v m
  filter_upwards [Metric.tendsto_nhds.mp (ratio_limit p c w t₀ b₀ v) _ j] with b t
  rw [← Real.dist_eq]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add t m).trans_eq (add_halves _))

theorem unique_read (p : 0 < τ) (a : cubeApproaches k o p θ u)
    (b : cubeApproaches k o p θ v) : u = v := by
  by_contra h
  have d := half_pos (dist_pos.mpr h)
  obtain ⟨s,f,g⟩ := ((a _ d).and (b _ d)).exists
  obtain ⟨i,m,n⟩ := (f.and g).exists
  rw [← Real.dist_eq,dist_comm] at m
  rw [← Real.dist_eq] at n
  exact (lt_irrefl _ ((dist_triangle _ _ _).trans_lt
    ((add_lt_add m n).trans_eq (add_halves _))))

end YMCS.Marked.Shell.LocalPhase
end
