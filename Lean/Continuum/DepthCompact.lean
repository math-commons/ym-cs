import DepthNormal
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
open Germ YMCS.HighForm.Series YMCS.AbsoluteSeries YMCS.AbsoluteComposition
open YMCS.Evaluation YMCS.MeanSeries YMCS.Degrees YMCS.SeriesGradient
open YMCS.SpatialCost YMCS.ClassicalTail YMCS.RowSubstitution
open YMCS.Variation.Depth

variable {J I : Type} [Fintype J] [Fintype I]

open Metric
open scoped NNReal ENNReal
variable {c : ℝ} {F G : ℕ → Series J}

lemma coalesce (hc : 0 < c) (e : c < 1)
    (a : ∀ i, ‖F i‖ ≤ K) (b : ∀ i, ‖G i‖ ≤ K)
    (t : ∀ x : J → ℝ, ‖x‖ ≤ c →
      Tendsto (fun i => evaluateReal (F i) x - evaluateReal (G i) x) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, Below n
      (fun i => evaluateReal (F (φ i))) (fun i => evaluateReal (G (φ i))) := by
  obtain ⟨P,Q,φ,m,s,u⟩ := extract_terms F G a b
  have l₁ := limit_forms (F := F ∘ φ) (fun i => a (φ i)) s
  have l₂ := limit_forms (F := G ∘ φ) (fun i => b (φ i)) u
  have g : expansionAt P =ᶠ[𝓝 0] expansionAt Q := by
    filter_upwards [closedBall_mem_nhds (0 : J → ℝ) hc] with x hx
    have i := (l₁.1 c hc.le e).tendsto_at hx
    have j := (l₂.1 c hc.le e).tendsto_at hx
    rw [mem_closedBall,dist_zero_right] at hx
    exact sub_eq_zero.mp (tendsto_nhds_unique (i.sub j) ((t x hx).comp m.tendsto_atTop))
  refine ⟨φ,m,fun _ k _ v => ⟨_,l₁.2 k v,?_⟩⟩
  rw [d_agree g]
  exact l₂.2 k v

lemma settled (hc : 0 ≤ c) (e : c < 1)
    (a : ∀ i, ‖F i‖ ≤ K) (b : ∀ i, ‖G i‖ ≤ K)
    (s : ∀ n, Below n (fun i => evaluateReal (F i)) (fun i => evaluateReal (G i))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ v, ‖v‖ ≤ c →
      ‖evaluateReal (F i) v - evaluateReal (G i) v‖ ≤ ε := by
  have w (k) : YMCS.Variation.Depth.Joint
      (fun i => coeffAt (evaluateReal (F i)) k) (fun i => coeffAt (evaluateReal (G i)) k) :=
    (YMCS.Variation.Depth.Joint.multi (s (k+1) k (Nat.lt_succ_self _))).map
      (continuous_id.const_smul ((k.factorial:ℝ)⁻¹))
  choose P x y using w
  have f := series_cube hc e F a x
  have g := series_cube hc e G b y
  intro ε p
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp f _ (half_pos p),
    Metric.tendstoUniformlyOn_iff.mp g _ (half_pos p)] with i h j v hv
  have m : v ∈ closedBall 0 c := by simpa
  rw [← dist_eq_norm]
  exact (dist_triangle_left _ _ (expansionAt P v)).trans
    ((add_le_add (h _ m).le (j _ m).le).trans (add_halves _).le)
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
