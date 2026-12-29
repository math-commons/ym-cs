import TorusStressSingle
/-! Only the length times the local derivative bound needs to vanish. The bound itself can grow as the span shrinks. -/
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
variable {G : ι → ℝ → ℝ}
variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}
variable {U H : Mesh 1 → ℝ}

lemma wedge_bound (p : Primitive B F) (d : Primitive F G) (c : ∀ i, OnPos (G i))
    (i : ι) (r : 1 < t) (a : 0 ≤ x) (m : ∀ s ∈ Set.Ioo 1 t, |G i s| ≤ x) :
    |wedge (G i) t| ≤ x*(t-1) := by
  obtain ⟨u,v,h⟩ := p.sample i one_pos r
  obtain ⟨s,j,y⟩ := d.sample i one_pos v.1
  rw [wedge_eq p d c i (zero_lt_one.trans r) r.ne',chord,← h]
  have e := m s ⟨j.1,j.2.trans v.2⟩
  rw [y,abs_div,abs_of_pos (sub_pos.mpr v.1),div_le_iff₀ (sub_pos.mpr v.1)] at e
  exact e.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right v.2.le _) a)

def SmallMixed (k : ℤ) (L : Period) (H : Mesh 1 → ℝ) : Prop :=
  ∃ K : Mesh 1 → ℝ, Tendsto (fun q => K q * H q) (approach thermalNode L) (𝓝 0) ∧
    ∀ᶠ q in approach thermalNode L, 0 ≤ K q ∧
      ∀ s ∈ Set.Ioo 1 (1+H q), |mixedDiff q k s| ≤ K q*q.a^5

theorem SmallMixed.wedge_zero (w : SmallMixed k L H) (m : ∀ q, 0 < H q) :
    Tendsto (fun q => wedge (feedback q k) (1+H q)) (approach thermalNode L) (𝓝 0) := by
  obtain ⟨K,u,c⟩ := w
  have v := u.const_mul 16
  rw [mul_zero] at v
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [c,v.eventually (gt_mem_nhds e)] with q y z
  rw [Real.dist_eq,sub_zero]
  rw [← mul_assoc] at z
  refine lt_of_le_of_lt ?_ z
  have a := lt_add_of_pos_right (1:ℝ) (m q)
  have d := wedge_bound (thru_mark k) (mark_primitive k) (fun r _ => feedback_cont r k)
    q a (mul_nonneg (show (0:ℝ) ≤ 16 by norm_num) y.1)
  rw [add_sub_cancel_left] at d
  apply d
  intro s j
  have b := pow_pos q.pos 5
  rw [feedback,abs_div,abs_of_pos b,abs_mul,abs_of_pos (show (0:ℝ)<16 by norm_num),
    div_le_iff₀ b,mul_assoc]
  exact mul_le_mul_of_nonneg_left (y.2 s j) (by norm_num)

end YMCS.Marked.Stress
end
