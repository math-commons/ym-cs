import DepthBend

/-! Evaluation and symmetry of the fourth derivative. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}
open YMCS.Variation Mixed.Susceptibility
open Continuation

def quadri (T : Tensor M 3) (a b c d : Vars M) :=
  ∑ e, a e * ∑ v, T e v * (b (v 0) * c (v 1) * d (v 2))

lemma quadri_sub (T U : Tensor M 3) (a b c d : Vars M) :
    quadri (T-U) a b c d = quadri T a b c d - quadri U a b c d := by
  simp only [quadri,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_sub]

lemma quadri_last (T : Tensor M 3) (a b c d e : Vars M) :
    quadri T a b c (d-e) = quadri T a b c d - quadri T a b c e := by
  simp only [quadri,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma quadri_entry (T : Tensor M 3) (e : AngleSlot M) (b c d : Vars M) :
    quadri T (unit e) b c d = ∑ v, T e v * (b (v 0) * c (v 1) * d (v 2)) := by
  simp [quadri,unit,Pi.single_apply,ite_mul]

lemma quadri_expand (T : Tensor M 3) (a b c d : Vars M) :
    quadri T a b c d = ∑ e, a e * quadri T (unit e) b c d := by
  simp only [quadri_entry]
  rfl

lemma HistoryAt.fourth (x : HistoryAt l τ M) (a b c d : Vars M) :
    D₄ x.action 0 a b c d = quadri (x.jet 3) a b c d := by
  conv_lhs => rw [← split_inputs a]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,quadri]
  refine sum_congr rfl fun e _ => congrArg (a e * ·) ?_
  have h := expand_slots (β := x.β) (F := x.F) e ![b,c,d]
  simp only [iteratedFDeriv_succ_apply_right,Fin.prod_univ_three] at h
  exact h

lemma quadri_limit {T : Tensor M 3} {U : ℕ → Tensor M 3} (t : Tendsto U atTop (𝓝 T))
    {x y z r : ℕ → Vars M} {a b c d : Vars M}
    (u : Tendsto x atTop (𝓝 a)) (v : Tendsto y atTop (𝓝 b))
    (w : Tendsto z atTop (𝓝 c)) (s : Tendsto r atTop (𝓝 d)) :
    Tendsto (fun n => quadri (U n) (x n) (y n) (z n) (r n)) atTop (𝓝 (quadri T a b c d)) :=
  tendsto_finsetSum _ fun e _ => (tendsto_pi_nhds.mp u e).mul
    (tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t e) i).mul
      (((tendsto_pi_nhds.mp v (i 0)).mul (tendsto_pi_nhds.mp w (i 1))).mul
        (tendsto_pi_nhds.mp s (i 2))))

variable {T U : Tensor M 3}

lemma Arrives.fourth {x : ℕ → HistoryAt l τ M} (h : Arrives x T) (a b c d : Vars M) :
    Tendsto (fun n => D₄ (x n).action 0 a b c d) atTop (𝓝 (quadri T a b c d)) := by
  simp only [HistoryAt.fourth]
  exact quadri_limit h.2 tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

lemma Accum.perm12 (h : Accum l τ T) (a b c d : Vars M) :
    quadri T a b c d = quadri T b a c d := by
  obtain ⟨x,z⟩ := h
  exact tendsto_nhds_unique ((z.fourth a b c d).congr
    fun i => fourth₁₂ (Mixed.analytic (Inputs.solved (x i).live)) a b c d) (z.fourth b a c d)

lemma Accum.perm23 (h : Accum l τ T) (a b c d : Vars M) :
    quadri T a b c d = quadri T a c b d := by
  obtain ⟨x,z⟩ := h
  exact tendsto_nhds_unique ((z.fourth a b c d).congr
    fun i => fourth₂₃ (Mixed.analytic (Inputs.solved (x i).live)) a b c d) (z.fourth a c b d)

lemma Accum.perm34 (h : Accum l τ T) (a b c d : Vars M) :
    quadri T a b c d = quadri T a b d c := by
  obtain ⟨x,z⟩ := h
  exact tendsto_nhds_unique ((z.fourth a b c d).congr
    fun i => fourth₃₄ (Mixed.analytic (Inputs.solved (x i).live)) a b c d) (z.fourth a b d c)

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
