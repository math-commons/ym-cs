import SignedFiveCloseLaw
/-! Simultaneous control of normalized products and their marginals on the whole small-field event. -/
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


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

theorem core_ready (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c) (w : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ (x : Fin n → Site q.sides) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
        Nearby (beta 1 q.a) k x (coreLaw (beta 1 q.a) k t) C (q.a^(j+1)) := by
  obtain ⟨B,b,r₀⟩ := all_products k h w
  let C := baseBound n B
  refine ⟨C,base_ge _ b.le,fun j => ?_⟩
  filter_upwards [r₀,global_mass k h p y (j+1),
    outer_boxes k h p y (show 0 < 7 by decide) n (j+1),
    (spacing L).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    spare_power L (2*(C+1)) j] with q r g e a d x t z
  refine ⟨fun _ v => r.raw x v,fun A v => ?_⟩
  have b₀ : q.a^(j+1+1) ≤ 1/2 :=
    (pow_le_of_le_one q.pos.le (by linarith) (by omega)).trans a.le
  refine (core_difference (r.raw x v)
    (integ _ _ (scatter_meas (fun i => (v i).meas)) (scatter_small (fun i => (v i).small)))
    (scatter_outer e x v z) (g t z) b₀).trans ?_
  rw [mul_assoc,add_mul,one_mul] at d
  exact d

end YMCS.Marked.Shell.LocalPhase
end
