import DepthStart

/-! Compactness and one-step descent on any fixed grid. -/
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

def Reaches (x : ℕ → HistoryAt l τ M) (T : FormAt M p) :=
  Tendsto (fun i => (x i).n) atTop atTop ∧ Tendsto (fun i => (x i).form p) atTop (𝓝 T)

def Cluster (l : ℕ+) (τ : ℝ) (T : FormAt M p) :=
  ∃ x : ℕ → HistoryAt l τ M, Reaches x T

lemma form_eval {T : FormAt M p} {x : ℕ → HistoryAt l τ M} (h : Reaches x T)
    {u : ℕ → Fin p → Vars M} {v : Fin p → Vars M} (g : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun i => (x i).form p (u i)) atTop (𝓝 (T v)) := by
  have r : Continuous (fun z : FormAt M p × (Fin p → Vars M) => z.1 z.2) := by fun_prop
  exact (r.tendsto _).comp (h.2.prodMk_nhds g)

lemma select_form (a : PerSite l τ p) (x : ℕ → HistoryAt l τ M)
    (h : Tendsto (fun n => (x n).n) atTop atTop) :
    ∃ (T : FormAt M p) (φ : ℕ → ℕ), StrictMono φ ∧ Reaches (x ∘ φ) T := by
  obtain ⟨K,_,g⟩ := a
  letI := multi_finite (E := Vars M) (F := ℝ) (n := p)
  letI : ProperSpace (FormAt M p) := FiniteDimensional.proper ℝ _
  have s : ∀ n, (x n).form p ∈ Metric.closedBall (0 : FormAt M p) (sites M * K) := by
    intro n
    rw [Metric.mem_closedBall,dist_zero_right]
    exact g (x n)
  obtain ⟨T,_,φ,q,v⟩ := (isCompact_closedBall _ _).tendsto_subseq s
  exact ⟨T,φ,q,h.comp q.tendsto_atTop,v⟩

theorem Cluster.predecessor {T : FormAt M p} (b : Cluster l τ T) (a : PerSite l τ p) :
    ∃ (U : FormAt (fine l M) p) (x : ℕ → Transition l τ M),
      Reaches (fun i => (x i).next) T ∧ Reaches (fun i => (x i).old) U := by
  obtain ⟨x,d,z⟩ := b
  obtain ⟨n,w⟩ := eventually_atTop.mp (d.eventually (eventually_ge_atTop 1))
  choose y e using fun i => (x (i+n)).peel (w _ (Nat.le_add_left n i))
  have h : Reaches (fun i => (y i).next) T := by
    simp_rw [← e]
    exact ⟨d.comp (tendsto_add_atTop_nat n),z.comp (tendsto_add_atTop_nat n)⟩
  have v : Tendsto (fun i => (y i).old.n) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [h.1.eventually (eventually_ge_atTop (j+1))] with i b
    exact Nat.le_of_succ_le_succ b
  obtain ⟨U,φ,q,u⟩ := select_form a _ v
  exact ⟨U,y ∘ φ,⟨h.1.comp q.tendsto_atTop,h.2.comp q.tendsto_atTop⟩,u⟩

variable {x y : ℕ → Transition l τ M}

theorem transfer_limit (hl : 2 ≤ l.val) (ht : 0 < τ) (hp : 3 ≤ p) (h : Prior l τ p)
    {T T' : FormAt M p} {U U' : FormAt (fine l M) p}
    (a : Reaches (fun i => (x i).next) T) (b : Reaches (fun i => (y i).next) T')
    (u : Reaches (fun i => (x i).old) U) (w : Reaches (fun i => (y i).old) U')
    (v : Fin p → Vars M) :
    (T-T') v = (l.val:ℝ) * (U-U') (linearLimit l τ ∘ v) := by
  have m (z : ℕ → Transition l τ M) (g : Grows z) :
      Tendsto (fun i => (z i).linear ∘ v) atTop (𝓝 (linearLimit l τ ∘ v)) :=
    tendsto_pi_nhds.mpr fun j => linear_limit hl ht g (v j)
  have r := (form_eval a (tendsto_const_nhds (x := v))).sub
    ((form_eval u (m x u.1)).const_mul (l.val:ℝ))
  have s := (form_eval b (tendsto_const_nhds (x := v))).sub
    ((form_eval w (m y w.1)).const_mul (l.val:ℝ))
  obtain ⟨_,f,g⟩ := supplement_joint (x := x) (y := y) hl ht u.1 w.1 (h _ _ u.1 w.1) hp v
  have e := (tendsto_nhds_unique r f).trans (tendsto_nhds_unique s g).symm
  rw [_root_.sub_apply,_root_.sub_apply,mul_sub]
  linear_combination e

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
