import SignedFiveLargeFive
/-! Exact finite rank criterion. The rank bound is arbitrary and fixed before taking the large-size limit. -/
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
def bandTest (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ : ℝ) (r : ℕ) :=
  ∃ s : ℝ, 0 < s ∧ ∃ u : ℝ, 128*u*((r:ℝ)+1) ≤ 1 ∧ ready r 1 (3440*u) ∧
    integralTest k o p θ s u ((r:ℝ)+1/4)

theorem band_iff (p : 0 < τ) (c : Candidate 1 k P) (w : 1 < o.val)
    (t₀ : 0 < θ) (b₀ : θ < 1) (j : 0 < r) :
    finiteRank P r ↔ bandTest k o p θ r := by
  constructor
  · rintro ⟨s,h,z,d,μ,i,l,_,f,_⟩
    obtain ⟨a,b⟩ := large_five f
    have e : Real.exp (Real.log (d:ℝ)) < (r:ℝ)+1/4 := by
      rw [Real.exp_log (by positivity)]
      exact (show (d:ℝ) ≤ r by exact_mod_cast l).trans_lt (by linarith)
    obtain ⟨L,v,⟨m,g⟩,q⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((a.eventually (LimitRank.enough r 1)).and (b.eventually (gt_mem_nhds e)))).exists
    exact ⟨L*s,mul_pos v h,Five.delta (Five.box P (L*s)),m,g,
      (integral_iff p (mul_pos v h) c w t₀ b₀ _ (by positivity)).mpr ⟨le_rfl,le_of_lt q⟩⟩
  rintro ⟨s,h,u,l,e,g⟩
  have a : Reliable k (activeRoute o p o.val θ) :=
    reliable_route o p (measured_grows o p (grid_unlimited w t₀)) k
  have i := accepted_band a h c w t₀.le b₀ j l one_pos e
    ((integral_screen k p h w t₀ b₀ _ (by positivity)).mp g) 0
  rw [unslide] at i
  exact ⟨s,h,i⟩

end YMCS.Marked.Shell.LocalPhase
end
