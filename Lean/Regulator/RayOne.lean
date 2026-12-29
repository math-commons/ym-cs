import RayValue
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

theorem one_block (hl : 9 ≤ l.val) (c : Charges p γ D D' V d H)
    (a : CapLimits p γ D D' V d H) : OneBlock l k := by
  intro R g hR hg L v s
  have h : 0 < log l.val :=
    log_pos (by exact_mod_cast (show 1 < l.val by omega))
  letI : (path R (log l.val) L s).NeBot :=
    Refinements.nonempty _ (thermal_available hR L v) h 0 s
  have u : Tendsto (coarse l s g) (path R (log l.val) L s) (𝓝 (4*exp s/g)) :=
    ((scale_limit h s R L).rexp.const_mul _).div_const _
  have q : 0 < 4*exp s/g := by positivity
  obtain ⟨j,z⟩ := c.reference (by omega) q
  have b := depth_limit h s R L
  have r : Tendsto lengths (path R (log l.val) L s) (𝓝 L) :=
    (node R (log l.val) s L).snd_nhds
  have t := side_limit (U := Mesh.sides) (P := L) h s (fun i => (tendsto_pi_nhds.mp r) i)
  have e := side_limit (U := fun m => cube m.ref) (P := fun _ => R)
    h s (fun _ => ref_limit R (log l.val) s L)
  have x := c.arbitrary hl a q u b z t (fun i => mul_pos (v i) (exp_pos _))
  have y := c.arbitrary hl a q u b z e (fun _ => mul_pos hR (exp_pos _))
  rw [original hg] at x y
  exact at_reference hR hg k L s (log l.val) x y

end
end YMCS.Torus.ObservationGrid
