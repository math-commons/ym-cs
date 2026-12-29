import UniqueCompact

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open scoped Matrix.Norms.L2Operator

def Small (r : ℝ) (U : Field M) : Prop := ∀ e, op.d (U e) 1 < r

lemma deq (u v : SU) : op.d u v = dist u v := by
  change ‖u.val - v.val‖ = dist u.val v.val
  rw [dist_eq_norm]

lemma small_iff {r : ℝ} (a : 0 < r) {U : Field M} : Small r U ↔ dist U 1 < r := by
  simp only [Small,deq]
  exact (dist_pi_lt_iff a).symm

theorem near_small {r : ℝ} (a : 0 < r) : ∀ᶠ U in 𝓝 (1:Field M), Small r U :=
  by
    filter_upwards [Metric.ball_mem_nhds (1:Field M) a] with U h using (small_iff a).mpr h

lemma small_mono {r s : ℝ} {U : Field M} (h : Small r U) (e : r ≤ s) : Small s U :=
  fun i => (h i).trans_le e

lemma small_one {r : ℝ} (h : 0 < r) : Small r (1:Field M) :=
  fun _ => by rw [Pi.one_apply,op.zero]; exact h

lemma obtain_ball {P : Field M → Prop} (h : ∀ᶠ V in 𝓝 1, P V) :
    ∃ r : ℝ, 0 < r ∧ ∀ V, Small r V → P V := by
  obtain ⟨r,a,k⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r,a,fun _ b => k ((small_iff a).mp b)⟩

lemma obtain_pair {N : Shape} {P : Field M × Field N → Prop}
    (h : ∀ᶠ p in 𝓝 (1,1), P p) :
    ∃ r : ℝ, 0 < r ∧ ∀ V U, Small r V → Small r U → P (V,U) := by
  obtain ⟨r,a,k⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r,a,fun V U b c => k ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt ((small_iff a).mp b) ((small_iff a).mp c)

lemma jump_parent (x : Site (fine l M)) (i : Axis) :
    parent l M (step x i) = parent l M x ∨
    parent l M (step x i) = step (parent l M x) i := by
  have e := congrArg (parent l M) (corners (l := l) (M := M) x i)
  rw [parent_start,jump] at e
  split at e
  · rw [TreeQuotient.length,← aligned,parent_start] at e
    exact Or.inr e
  · simp only [TreeQuotient.offset,List.map_nil,List.sum_nil,add_zero,parent_start] at e
    exact Or.inl e

lemma frame_d (g : Frames M) (U W : Field M) (e : Site M × Axis) :
    op.d (rotate g U e) (rotate g W e) = op.d (U e) (W e) := by
  simp only [rotate,op.right,op.left]

theorem jumps {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {g : Frames M} {V : Field M}
    (a : Small r V) (b : Small s (rotate g V)) : Small (r+s) (rotate (expand l M g) 1) := by
  rintro ⟨x,i⟩
  rcases jump_parent (l := l) (M := M) x i with h | h
  · simp only [rotate,expand,Function.comp_apply,h,Pi.one_apply,mul_one,mul_inv_cancel,op.zero]
    exact add_pos hr hs
  · let j := (parent l M x,i)
    change op.d (g (parent l M x) * 1 * (g (parent l M (step x i)))⁻¹) 1 < _
    rw [h]
    refine (op.triangle (rotate g 1 j) (rotate g V j) 1).trans_lt (add_lt_add ?_ (b j))
    rw [frame_d,deq,dist_comm,← deq]
    exact a j

theorem lifted_bound {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) {g : Frames M}
    {V : Field M} {U : Field (fine l M)} (a : Small r V) (b : Small s (rotate g V))
    (u : Small t U) : Small (t+(r+s)) (rotate (expand l M g) U) := by
  intro e
  refine (op.triangle _ (rotate (expand l M g) 1 e) _).trans_lt
    (add_lt_add ?_ (jumps hr hs a b e))
  rw [frame_d]
  exact u e

end
end YMCS.Torus.Vacuum.Slice
