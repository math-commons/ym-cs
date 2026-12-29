import DepthCluster

/-! Differentiate the infinitesimal Ward identity in arbitrary order.
Common lower derivatives annihilate every gradient in the difference. -/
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
open YMCS.Stationary YMCS.Stationary.Reduced Assembly.Moving
open YMCS.Variation.Depth

open Infinitesimal
variable {T U : FormAt M p}

lemma Cluster.permute (h : Cluster l τ T) (v : Fin p → Vars M) (σ : Equiv.Perm (Fin p)) :
    T (v ∘ σ) = T v := by
  obtain ⟨x,z⟩ := h
  exact tendsto_nhds_unique ((form_eval z (tendsto_const_nhds (x := v ∘ σ))).congr
    (fun i => (Mixed.analytic (Inputs.solved (x i).live)).iteratedFDeriv_comp_perm v σ))
    (form_eval z tendsto_const_nhds)

lemma HistoryAt.ward_all (x : HistoryAt l τ M) (q : Site M → Axis → ℝ)
    (v : Fin p → Vars M) :
    YMCS.Variation.Depth.cross (D₁ x.action) (generator q) v =
      -x.form (p+1) (Fin.snoc v (Infinitesimal.gradient q)) := by
  have s := Inputs.solved x.live
  have e : YMCS.Variation.Depth.act (D₁ x.action) (generator q) =ᶠ[𝓝 0] fun _ => 0 :=
    Infinitesimal.ward s q
  have n : D₁ x.action 0 = 0 := vacuum_slope s
  unfold YMCS.Variation.Depth.cross HistoryAt.form
  rw [d_agree e,n,_root_.zero_apply,zero_add,Infinitesimal.base]
  change dAt p (fun _ : Vars M => (0:ℝ)) v - _ =
    -dAt (p+1) x.action (Fin.snoc v _)
  rw [d_snoc]
  unfold dAt
  rw [iteratedFDeriv_fun_zero]
  exact zero_sub _

lemma gradient_last {T U : FormAt M (p+1)} (k : 1 ≤ p) (a : Prior l τ (p+1))
    (h : Cluster l τ T) (j : Cluster l τ U)
    (q : Site M → Axis → ℝ) (v : Fin p → Vars M) :
    (T-U) (Fin.snoc v (Infinitesimal.gradient q)) = 0 := by
  obtain ⟨x,r⟩ := h
  obtain ⟨y,s⟩ := j
  have i := (a x y r.1 s.1).derivative
  have m : SmoothAtZero (fun _ : ℕ => generator q) := fun _ => smooth_field q
  have g : Below p (fun _ : ℕ => generator q) (fun _ => generator q) :=
    fun _ _ _ => YMCS.Variation.Depth.Joint.const _
  obtain ⟨_,b,c⟩ := cross_joint
    (fun n => reg (Mixed.analytic (Inputs.solved (x n).live))) m
    (fun n => reg (Mixed.analytic (Inputs.solved (y n).live))) m i g k v
  let z : Fin (p+1) → Vars M := Fin.snoc v (Infinitesimal.gradient q)
  have f := (form_eval r (tendsto_const_nhds (x := z))).neg
  have t := (form_eval s (tendsto_const_nhds (x := z))).neg
  have r₁ := tendsto_nhds_unique f (b.congr fun n => (x n).ward_all q v)
  have r₂ := tendsto_nhds_unique t (c.congr fun n => (y n).ward_all q v)
  exact sub_eq_zero.mpr (neg_injective (r₁.trans r₂.symm))

lemma gradient_any (k : 2 ≤ p) (a : Prior l τ p) (h : Cluster l τ T) (j : Cluster l τ U)
    (q : Site M → Axis → ℝ) (v : Fin p → Vars M) (i : Fin p)
    (e : v i = Infinitesimal.gradient q) : (T-U) v = 0 := by
  cases p with
  | zero => omega
  | succ p =>
    let σ := Equiv.swap (Fin.last p) i
    have m : (v ∘ σ) (Fin.last p) = Infinitesimal.gradient q := by simp [σ,e]
    have w := gradient_last (by omega : 1 ≤ p) a h j q (Fin.init (v ∘ σ))
    rw [← m,Fin.snoc_init_self,_root_.sub_apply,h.permute,j.permute] at w
    exact w

theorem change_all (k : 2 ≤ p) (a : Prior l τ p) (h : Cluster l τ T) (j : Cluster l τ U)
    (v w : Fin p → Vars M)
    (e : ∀ i, ∃ q : Site M → Axis → ℝ, v i - w i = Infinitesimal.gradient q) :
    (T-U) v = (T-U) w := by
  have eq (s : Finset (Fin p)) : (T-U) (fun i => if i ∈ s then v i else w i) = (T-U) w := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let f := fun i => if i ∈ s then v i else w i
      have r : (fun z => if z ∈ insert i s then v z else w z) = Function.update f i (v i) := by
        ext z
        by_cases u : z = i <;> simp [f,u]
      have b : Function.update f i (w i) = f := by
        exact (congrArg (Function.update f i) (show w i = f i by simp [f,hi])).trans
          (Function.update_eq_self i f)
      obtain ⟨q,d⟩ := e i
      have g := gradient_any k a h j q (Function.update f i (v i-w i)) i (by simpa using d)
      rw [ContinuousMultilinearMap.map_update_sub,b,sub_eq_zero] at g
      rw [r,g]
      exact ih
  simpa using eq univ

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
