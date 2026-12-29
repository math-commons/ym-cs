import UniformDisk

namespace YMCS.MeshCauchy
open Complex Metric Finset
variable {X Y : Type*} {F G : X → ℂ → ℂ}

variable {a : ℝ}

/-- A lower bound at the centers is enough even for a family with
no common domain beyond the given disks. -/
theorem Uniform.lower (u : Uniform F) (ha : 0 < a) (p : ∀ x, a ≤ ‖F x 0‖) :
    ∃ b : ℝ, 0 < b ∧ ∀ x z, ‖z‖ ≤ b → a/2 ≤ ‖F x z‖ := by
  obtain ⟨r,M,h,m,w⟩ := u
  let D := M/(r/2)
  have pos : 0 < D := by unfold D; positivity
  refine ⟨min (r/2) ((a/2)/D),by positivity,?_⟩
  intro x z le
  obtain ⟨l,t⟩ := le_min_iff.mp le
  have k := oscillation (f := F x) (M := M) (half_pos h) (half_pos h).le
    (fun i e => (w x i (by linarith)).1) (fun i e => (w x i (by linarith)).2)
    l (by simpa using (half_pos h).le : ‖(0:ℂ)‖ ≤ r/2)
  rw [zero_sub,norm_neg] at k
  have d : ‖F x 0 - F x z‖ ≤ a/2 := k.trans (by rw [mul_comm]; exact (le_div_iff₀ pos).mp t)
  linarith [p x,norm_sub_norm_le (F x 0) (F x z)]

theorem Uniform.inv (u : Uniform F) (ha : 0 < a) (p : ∀ x, a ≤ ‖F x 0‖) :
    Uniform (fun x z => (F x z)⁻¹) := by
  obtain ⟨r,h,w⟩ := u.lower ha p
  obtain ⟨s,M,v,_,b⟩ := u
  refine ⟨min r s,(a/2)⁻¹,lt_min h v,by positivity,?_⟩
  intro x z le
  obtain ⟨i,j⟩ := le_min_iff.mp le
  have t := w x z i
  exact ⟨(b x z j).1.inv (norm_pos_iff.mp ((half_pos ha).trans_le t)),
    by rw [norm_inv]; exact inv_anti₀ (half_pos ha) t⟩

theorem Uniform.div (u : Uniform F) (v : Uniform G) (ha : 0 < a) (p : ∀ x, a ≤ ‖G x 0‖) :
    Uniform (fun x z => F x z / G x z) := by
  simpa only [div_eq_mul_inv] using u.mul (v.inv ha p)

end YMCS.MeshCauchy
