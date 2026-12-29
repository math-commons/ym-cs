import LogCoordinates

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate
namespace YMCS.Torus.Vacuum.Angular
open Colour Prediction Germ
noncomputable section

def undo := analytic.localInverse linear (by simp)

lemma undo_zero : undo 0 = 0 := by
  rw [← test_zero]
  exact (analytic.localInverse_apply_image linear (by simp)).trans test_zero.symm

lemma undo_reg : ContDiffAt ℝ ω undo 0 := by
  rw [← test_zero]
  exact analytic.to_localInverse linear (by simp)

lemma undo_right : ∀ᶠ z in 𝓝 0, test (undo z) = z := by
  rw [← test_zero]
  exact (analytic.hasStrictFDerivAt' linear (by simp)).eventually_right_inverse

def angle (U : SU) := undo (get U)
lemma angle_one : angle 1 = 0 := by rw [angle,get_one,undo_zero]

lemma get_near : Tendsto get (𝓝 1) (𝓝 0) := by
  let N : Shape := fun _ => 1
  have a : Tendsto (fun U : SU => (fun _ => U : Field N)) (𝓝 1) (𝓝 1) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_id
  exact tendsto_pi_nhds.mp ((cont_coord (M := N)).comp a) (0,0)

lemma angle_near : Tendsto angle (𝓝 1) (𝓝 0) := by
  have e := undo_reg.continuousAt.tendsto
  rw [undo_zero] at e
  exact e.comp get_near

theorem analytic_angle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {U : E → SU}
    (h : LinkAt U x) (e : U x = 1) : ContDiffAt ℝ ω (fun z => angle (U z)) x := by
  have u : ContDiffAt ℝ ω undo (get (U x)) := by rw [e,get_one]; exact undo_reg
  exact u.comp x (get_at h e)

lemma back : ∀ᶠ U in 𝓝 1, curve (get U) 1 = U := by
  let N : Shape := fun _ => 1
  have a : Tendsto (fun U : SU => (fun _ => U : Field N)) (𝓝 1) (𝓝 1) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_id
  filter_upwards [a.eventually (recover_near (M := N))] with U h
  exact congrFun h (0,0)

lemma put_limit : Tendsto put (𝓝 0) (𝓝 1) := by
  rw [tendsto_subtype_rng]
  have e : Tendsto (fun z => (put z).val) (𝓝 0) (𝓝 (put 0).val) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (put_at i j).continuousAt.tendsto
  rw [put_zero] at e
  exact e

theorem angle_put : ∀ᶠ U in 𝓝 1, put (angle U) = U := by
  filter_upwards [back,(put_limit.comp angle_near).eventually back,get_near.eventually undo_right]
    with U f g e
  change get (put (angle U)) = get U at e
  change curve (get (put (angle U))) 1 = put (angle U) at g
  rw [← g,e,f]

open scoped Matrix.Norms.L2Operator in
theorem uniform_ball {ρ : ℝ} (hp : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ U : SU, dist U 1 < η → put (angle U) = U ∧ ∀ i, |angle U i| < ρ := by
  have a : ∀ᶠ U in 𝓝 1, ∀ i, |angle U i| < ρ := by
    refine eventually_all.mpr fun i => ?_
    have e := (tendsto_pi_nhds.mp angle_near i).abs
    simp only [Pi.zero_apply,abs_zero] at e
    exact e.eventually (gt_mem_nhds hp)
  obtain ⟨η,u,h⟩ := Metric.mem_nhds_iff.mp (angle_put.and a)
  exact ⟨η,u,fun _ he => h he⟩

end
end YMCS.Torus.Vacuum.Angular
