import RootInduction
import DepthResponse

/-! Keep all witnesses in each stage. Limits below are limits on
one fixed grid. The depth indices may follow unrelated subsequences. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}

structure HistoryAt (l : ℕ+) (τ : ℝ) (M : Shape) where
  n : ℕ
  β : ℝ
  C : Schur.Cov M
  F : Field M → ℝ
  live : Inputs.Stage l τ n M β C F

def HistoryAt.jet (x : HistoryAt l τ M) (p : ℕ) := coeff p x.β x.F

structure Transition (l : ℕ+) (τ : ℝ) (M : Shape) where
  old : HistoryAt l τ (fine l M)
  B : Branch l M old.β τ old.F
  ok : Solved τ M (old.β/l.val) (Schur.step l M τ old.C) B.output

def Transition.next (y : Transition l τ M) : HistoryAt l τ M :=
  ⟨y.old.n+1,y.old.β/l.val,Schur.step l M τ y.old.C,y.B.output,.step y.old.live y.B y.ok⟩

lemma HistoryAt.peel (x : HistoryAt l τ M) (h : 1 ≤ x.n) :
    ∃ y : Transition l τ M, x = y.next := by
  obtain ⟨n,β,C,F,w⟩ := x
  change 1 ≤ n at h
  cases w with
  | start => omega
  | @step G γ D A m y B v => exact ⟨⟨⟨m,γ,D,A,y⟩,B,v⟩,rfl⟩

def Arrives (x : ℕ → HistoryAt l τ M) (T : Tensor M p) :=
  Tendsto (fun i => (x i).n) atTop atTop ∧ Tendsto (fun i => (x i).jet p) atTop (𝓝 T)

def Accum (l : ℕ+) (τ : ℝ) (T : Tensor M p) :=
  ∃ x : ℕ → HistoryAt l τ M, Arrives x T

lemma Bounded.entry {T : Tensor M p} (h : Bounded 0 K T) (u : AngleSlot M) (v : ListOf M p) :
    |T u v| ≤ K := by
  have y : 1 ≤ weightAt 0 u v := one_le_prod fun i _ => weight_one le_rfl (apart_nn _ _)
  exact ((le_mul_of_one_le_left (abs_nonneg _) y).trans
    (single_le_sum (f := fun i => weightAt 0 u i * |T u i|)
      (fun i _ => mul_nonneg (w_pos _ _ _) (abs_nonneg _)) (mem_univ v))).trans (h u)

lemma Bounded.norm_le {T : Tensor M p} (h : Bounded 0 K T) (k : 0 ≤ K) :
    ‖T‖ ≤ K :=
  (pi_norm_le_iff_of_nonneg k).mpr fun u =>
    (pi_norm_le_iff_of_nonneg k).mpr fun v => by rw [Real.norm_eq_abs]; exact h.entry u v

lemma Bounded.closed {T : ℕ → Tensor M p} {S : Tensor M p}
    (h : ∀ i, Bounded t K (T i)) (z : Tendsto T atTop (𝓝 S)) : Bounded t K S := by
  intro u
  have v : Tendsto (fun n => rooted t (T n) u) atTop (𝓝 (rooted t S u)) :=
    tendsto_finsetSum _ fun i _ =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp z u) i).abs.const_mul _
  exact le_of_tendsto v (Eventually.of_forall fun i => h i u)

lemma Bounded.sub {T W : Tensor M p} (g : Bounded t K T) (h : Bounded t K W) :
    Bounded t (K+K) (T-W) := by
  have v : Bounded t K (-W) := by
    intro u
    simpa only [rooted,Pi.neg_apply,abs_neg] using h u
  exact g.add v

lemma uniform_root (a : AllStages l τ (p+1)) :
    ∃ K, 0 ≤ K ∧ ∀ {M : Shape} (x : HistoryAt l τ M), Bounded 0 K (x.jet p) := by
  obtain ⟨δ,L,h,k,u⟩ := a
  have d : 0 < δ/(3*(p+1:ℝ)) := by positivity
  exact ⟨_,initial_nn d k p,fun x => (of_decay h k (u x.live)).bound d k (by positivity)⟩

lemma extract (a : AllStages l τ (p+1)) (x : ℕ → HistoryAt l τ M)
    (h : Tendsto (fun n => (x n).n) atTop atTop) :
    ∃ (T : Tensor M p) (φ : ℕ → ℕ), StrictMono φ ∧ Arrives (x ∘ φ) T := by
  obtain ⟨K,k,g⟩ := uniform_root a
  have s : ∀ n, (x n).jet p ∈ Metric.closedBall (0 : Tensor M p) K := by
    intro n
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (g (x n)).norm_le k
  obtain ⟨T,_,φ,q,v⟩ := (isCompact_closedBall _ _).tendsto_subseq s
  exact ⟨T,φ,q,h.comp q.tendsto_atTop,v⟩

theorem Accum.predecessor {T : Tensor M p} (b : Accum l τ T) (a : AllStages l τ (p+1)) :
    ∃ (U : Tensor (fine l M) p) (x : ℕ → Transition l τ M),
      Arrives (fun i => (x i).next) T ∧ Arrives (fun i => (x i).old) U := by
  obtain ⟨x,d,z⟩ := b
  obtain ⟨n,w⟩ := eventually_atTop.mp (d.eventually (eventually_ge_atTop 1))
  choose y e using fun i => (x (i+n)).peel (w _ (Nat.le_add_left n i))
  have h : Arrives (fun i => (y i).next) T := by
    simp_rw [← e]
    exact ⟨d.comp (tendsto_add_atTop_nat n),z.comp (tendsto_add_atTop_nat n)⟩
  have v : Tendsto (fun i => (y i).old.n) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [h.1.eventually (eventually_ge_atTop (j+1))] with i b
    exact Nat.le_of_succ_le_succ b
  obtain ⟨U,φ,q,u⟩ := extract a _ v
  exact ⟨U,y ∘ φ,⟨h.1.comp q.tendsto_atTop,h.2.comp q.tendsto_atTop⟩,u⟩

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
