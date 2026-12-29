import DepthHessian
import RootExpansion
import SlotExchange

/-! Evaluation and symmetry of a limiting third derivative. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}

open YMCS.Variation Mixed.Susceptibility

def tri (T : Tensor M 2) (a b c : Vars M) :=
  ∑ e, a e * ∑ v, T e v * (b (v 0) * c (v 1))

lemma tri_sub (T U : Tensor M 2) (a b c : Vars M) :
    tri (T-U) a b c = tri T a b c - tri U a b c := by
  simp only [tri,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_sub]

lemma tri_last (T : Tensor M 2) (a b c d : Vars M) :
    tri T a b (c-d) = tri T a b c - tri T a b d := by
  simp only [tri,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma tri_entry (T : Tensor M 2) (e : AngleSlot M) (b c : Vars M) :
    tri T (unit e) b c = ∑ v, T e v * (b (v 0) * c (v 1)) := by
  simp [tri,unit,Pi.single_apply,ite_mul]

lemma tri_expand (T : Tensor M 2) (a b c : Vars M) :
    tri T a b c = ∑ e, a e * tri T (unit e) b c := by
  simp only [tri_entry]
  rfl

lemma HistoryAt.third (x : HistoryAt l τ M) (a b c : Vars M) :
    D₃ x.action 0 a b c = tri (x.jet 2) a b c := by
  conv_lhs => rw [← split_inputs a]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,tri]
  refine sum_congr rfl fun e _ => congrArg (a e * ·) ?_
  have h := expand_slots (β := x.β) (F := x.F) e ![b,c]
  simp only [iteratedFDeriv_succ_apply_right,Fin.prod_univ_two] at h
  exact h

lemma tri_limit {T : Tensor M 2} {U : ℕ → Tensor M 2} (t : Tendsto U atTop (𝓝 T))
    {x y z : ℕ → Vars M} {a b c : Vars M}
    (u : Tendsto x atTop (𝓝 a)) (v : Tendsto y atTop (𝓝 b)) (w : Tendsto z atTop (𝓝 c)) :
    Tendsto (fun n => tri (U n) (x n) (y n) (z n)) atTop (𝓝 (tri T a b c)) := by
  exact tendsto_finsetSum _ fun e _ => (tendsto_pi_nhds.mp u e).mul
    (tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t e) i).mul
      ((tendsto_pi_nhds.mp v (i 0)).mul (tendsto_pi_nhds.mp w (i 1))))

variable {T U : Tensor M 2}

lemma Arrives.third {x : ℕ → HistoryAt l τ M} (h : Arrives x T) (a b c : Vars M) :
    Tendsto (fun n => D₃ (x n).action 0 a b c) atTop (𝓝 (tri T a b c)) := by
  simp only [HistoryAt.third]
  exact tri_limit h.2 tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

lemma Accum.symm12 (h : Accum l τ T) (a b c : Vars M) :
    tri T a b c = tri T b a c := by
  obtain ⟨x,z⟩ := h
  exact tendsto_nhds_unique ((z.third a b c).congr
    fun i => change₁₂ (Mixed.analytic (Inputs.solved (x i).live)) a b c) (z.third b a c)

lemma Accum.symm23 (h : Accum l τ T) (a b c : Vars M) :
    tri T a b c = tri T a c b := by
  obtain ⟨x,z⟩ := h
  exact tendsto_nhds_unique ((z.third a b c).congr
    fun i => change₂₃ (Mixed.analytic (Inputs.solved (x i).live)) a b c) (z.third a c b)

open Infinitesimal

lemma Accum.gradient3 (hl : 2 ≤ l.val) (ht : 0 < τ) (h : Accum l τ T)
    (a b : Vars M) (q : Site M → Axis → ℝ) :
    tri T a b (Infinitesimal.gradient q) =
      -(hessian (Schur.Depth.limit l τ M) a (D₁ (generator q) 0 b) +
        hessian (Schur.Depth.limit l τ M) b (D₁ (generator q) 0 a)) := by
  obtain ⟨x,z⟩ := h
  have y (u v : Vars M) := HistoryAt.second_limit hl ht z.1 (a := u) (b := v)
    tendsto_const_nhds tendsto_const_nhds
  exact tendsto_nhds_unique ((z.third a b (Infinitesimal.gradient q)).congr
    fun i => Infinitesimal.cubic (Inputs.solved (x i).live) q a b) ((y _ _).add (y _ _)).neg

lemma Accum.replace3 (hl : 2 ≤ l.val) (ht : 0 < τ) (h : Accum l τ T) (j : Accum l τ U)
    {a b c d e f : Vars M}
    {q₁ q₂ q₃ : Site M → Axis → ℝ}
    (a₁ : a-d = Infinitesimal.gradient q₁) (a₂ : b-e = Infinitesimal.gradient q₂) (a₃ : c-f = Infinitesimal.gradient q₃) :
    tri (T-U) a b c = tri (T-U) d e f := by
  have swap (x y z) : tri (T-U) x y z = tri (T-U) y x z := by
    rw [tri_sub,tri_sub,h.symm12 x y z,j.symm12 x y z]
  have back (x y z) : tri (T-U) x y z = tri (T-U) x z y := by
    rw [tri_sub,tri_sub,h.symm23 x y z,j.symm23 x y z]
  have go (x y z w) (q) (u : z-w = Infinitesimal.gradient q) : tri (T-U) x y z = tri (T-U) x y w := by
    rw [← sub_eq_zero,← tri_last,u,tri_sub,h.gradient3 hl ht,j.gradient3 hl ht,sub_self]
  rw [go a b c f _ a₃,back a b f,go a f b e _ a₂,back a f e,
    swap a e f,back e a f,go e f a d _ a₁,back e f d,swap e d f]

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
