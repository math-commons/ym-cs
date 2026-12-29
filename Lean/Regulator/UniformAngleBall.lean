import UniformLinkBall
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open scoped Matrix.Norms.L2Operator
theorem to_link (p : 0 < r) : ∃ q : ℝ, 0 < q ∧
    ∀ {M : Shape} {x : Space M}, ‖x‖ < q → Small r (lift x) := by
  let N : Shape := fun _ => 1
  have c : Continuous (fun y : Angular.R => curve y 1) := by
    have e : Continuous (fun y : Angular.R => (fun _ => y : Space N)) :=
      continuous_pi (fun _ => continuous_id)
    exact (continuous_apply (0,0)).comp (cont_lift.comp e)
  have h := c.tendsto 0
  have z : curve 0 1 = 1 := congrFun (lift_zero (M := N)) (0,0)
  simp only [z] at h
  obtain ⟨q,o,f⟩ := Metric.mem_nhds_iff.mp (h.eventually (Metric.ball_mem_nhds _ p))
  refine ⟨q,o,fun {M a} x e => ?_⟩
  rw [deq]
  exact f (show a e ∈ Metric.ball 0 q by simpa using (norm_le_pi_norm a e).trans_lt x)

theorem field_box {x : Space M} (p : 0 < r) :
    ‖x‖ < r ↔ ∀ e i, |x e i| < r := by
  simp only [pi_norm_lt_iff p,Real.norm_eq_abs]

theorem fill_box {x : Space2 l M} (p : 0 < r) :
    ‖fill x‖ < r ↔ ∀ e i, |x e i| < r := by
  rw [field_box p]
  constructor
  · intro h e i
    have t := h e.val i
    rw [fill,dif_neg e.property] at t
    exact t
  intro h e i
  rw [fill]
  split
  · simpa using p
  · exact h _ _

theorem domain_around (p : 0 < r) :
    ∀ᶠ U in 𝓝 (1:Field M), ‖coord U‖ < r ∧ lift (coord U) = U :=
  (cont_coord.norm.eventually (gt_mem_nhds (by simpa using p))).and recover_near


end
end YMCS.Torus.Vacuum.Slice.Continuation
