import DepthRoot

/-! A fixed-grid argument. The finite rooted estimate only acts on
a fixed limiting difference, so the smoothing gauges need not converge. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}

def ExceptTop (l : ℕ+) (τ : ℝ) (p : ℕ) :=
  ∀ {M : Shape} {T T' : Tensor M p} {U U' : Tensor (fine l M) p}
    (a b : ℕ → Transition l τ M),
    Arrives (fun i => (a i).next) T → Arrives (fun i => (b i).next) T' →
    Arrives (fun i => (a i).old) U → Arrives (fun i => (b i).old) U' →
    ∀ K : ℝ, 0 ≤ K → Bounded 0 K (U-U') → Bounded 0 (K/2) (T-T')

theorem root_shrink (a : AllStages l τ (p+1)) (h : ExceptTop l τ p)
    {U V : Tensor M p} (u : Accum l τ U) (v : Accum l τ V) : U = V := by
  obtain ⟨K,k,g⟩ := uniform_root a
  have step (n : ℕ) : ∀ {N : Shape} {S T : Tensor N p}, Accum l τ S → Accum l τ T →
      Bounded 0 ((1/2:ℝ)^n * (K+K)) (S-T) := by
    induction n with
    | zero =>
      rintro N S T ⟨x,_,sx⟩ ⟨y,_,sy⟩
      rw [pow_zero,one_mul]
      exact (Bounded.closed (fun i => g (x i)) sx).sub (Bounded.closed (fun i => g (y i)) sy)
    | succ n ih =>
      intro N S T s t
      obtain ⟨S',x,r,d⟩ := s.predecessor a
      obtain ⟨T',y,r',d'⟩ := t.predecessor a
      rw [pow_succ,mul_right_comm,← div_eq_mul_one_div]
      exact h x y r r' d d' _ (by positivity) (ih ⟨_,d⟩ ⟨_,d'⟩)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (K+K)
  rw [zero_mul] at lim
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto lim (Eventually.of_forall
    (fun n => (step n u v).norm_le (by positivity)))))

def UniqueJet (l : ℕ+) (τ : ℝ) (p : ℕ) :=
  ∀ M : Shape, ∃ T : Tensor M p, ∀ x : ℕ → HistoryAt l τ M,
    Tendsto (fun i => (x i).n) atTop atTop → Arrives x T

lemma HistoryAt.example_seq (hl : 2 ≤ l.val) (ht : 0 < τ) (M : Shape) :
    ∃ x : ℕ → HistoryAt l τ M, Tendsto (fun i => (x i).n) atTop atTop := by
  choose F z using fun i => Inputs.stage_exists hl ht i M zero_lt_one
  exact ⟨fun i => ⟨i,1,_,F i,z i⟩,tendsto_id⟩

theorem unique_jet (hl : 2 ≤ l.val) (ht : 0 < τ)
    (a : AllStages l τ (p+1)) (h : ExceptTop l τ p) : UniqueJet l τ p := by
  intro M
  obtain ⟨x,d⟩ := HistoryAt.example_seq hl ht M
  obtain ⟨T,φ,_,u⟩ := extract a x d
  refine ⟨T,fun y t => ⟨t,?_⟩⟩
  by_contra bad
  rw [Metric.tendsto_nhds] at bad
  push Not at bad
  obtain ⟨ε,e,f⟩ := bad
  obtain ⟨j,w,r⟩ := exists_seq_forall_of_frequently f
  obtain ⟨S,ψ,_,v⟩ := extract a (y ∘ j) (t.comp w)
  have z := root_shrink a h (show Accum l τ S from ⟨_,v⟩) ⟨_,u⟩
  subst S
  obtain ⟨i,g⟩ := (Metric.tendsto_nhds.mp v.2 ε e).exists
  exact (r (ψ i)).not_gt g

lemma transferred (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D)
    (f : FaceTest l τ r D) (hp : p ≤ 4)
    (small : factor l p r Z D ≤ 1/2) (x : ℕ → Transition l τ M)
    (P : ℕ → Potential l M) (S : ℕ → EdgeRows l M)
    (s : ∀ i, Representative (x i).B (P i) (S i) r (Z/l.val))
    {T : Tensor M p} {U : Tensor (fine l M) p}
    (z : Tendsto (fun i => applyAt (S i) U) atTop (𝓝 T))
    (k : 0 ≤ K) (u : Bounded 0 K U) : Bounded 0 (K/2) T := by
  apply Bounded.closed _ z
  intro i
  have c := transport (s i) (f (x i).old.live (x i).B) hr hz hd le_rfl (by positivity) hp k u
  exact absorb c (by linarith only [mul_le_mul_of_nonneg_right small k])

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
