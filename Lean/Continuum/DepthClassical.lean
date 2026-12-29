import DepthHigher

/-! All classical derivatives, and all derivatives of the stationary
graph, converge on every fixed shape. The block threshold is uniform
in the derivative order and in the final grid. -/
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

theorem Prior.form_limit (hl : 2 ≤ l.val) (ht : 0 < τ) (g : Prior l τ (p+1)) :
    FormLimit l τ p := by
  intro N
  obtain ⟨x,a⟩ := HistoryAt.example_seq hl ht N
  have t (y : ℕ → HistoryAt l τ N) (b : Tendsto (fun i => (y i).n) atTop atTop) :
      YMCS.Variation.Depth.Joint (fun i => (x i).form p) (fun i => (y i).form p) :=
    YMCS.Variation.Depth.Joint.multi (g x y a b p (Nat.lt_succ_self _))
  obtain ⟨T,u,_⟩ := t x a
  refine ⟨T,?_⟩
  intro y b
  obtain ⟨S,v,w⟩ := t y b
  exact ⟨b,(tendsto_nhds_unique v u) ▸ w⟩

theorem prior_all (hl : 2 ≤ l.val) (ht : 0 < τ) (hr : 0 < r) (hz : 0 ≤ Z)
    (m : Smooth l τ r (Z/l.val)) (z : max Z (2*Z^5) < l.val)
    (s : UniqueJet l τ 2) (t : UniqueJet l τ 3) (a : Criterion.UniformDisk l τ) :
    ∀ p, Prior l τ p := by
  have g (n : ℕ) (hn : 5 ≤ n) : Prior l τ n := by
    induction n, hn using Nat.le_induction with
    | base => exact prior_five hl ht s t
    | succ n hn ih =>
      intro M x y b c k h v
      by_cases e : k < n
      · exact ih x y b c k e v
      obtain rfl : k = n := by omega
      obtain ⟨T,u⟩ := higher_limit hl ht hr hz m z hn ih (high_bounds ht a k hn) M
      exact ⟨_,form_eval (u x b) (tendsto_const_nhds (x := v)),form_eval (u y c) tendsto_const_nhds⟩
  intro p M x y b c
  exact (g (max p 5) (le_max_right _ _) x y b c).weaken (le_max_left _ _)

def PathLimit (l : ℕ+) (τ : ℝ) (p : ℕ) :=
  ∀ M : Shape, ∃ T : Multi (Vars M) (JointPoint l M) p,
    ∀ x : ℕ → Transition l τ M, Grows x →
      Tendsto (fun i => dAt p (x i).path) atTop (𝓝 T)

lemma transition_seq (hl : 2 ≤ l.val) (ht : 0 < τ) (M : Shape) :
    ∃ x : ℕ → Transition l τ M, Grows x := by
  choose F h using fun i => Inputs.stage_exists hl ht (i+1) M zero_lt_one
  let y : ℕ → HistoryAt l τ M := fun i => ⟨_,_,_,F i,h i⟩
  choose x d using fun i => (y i).peel (Nat.succ_pos i)
  refine ⟨x,?_⟩
  have e (i) : (x i).old.n = i := Nat.succ.inj (congrArg HistoryAt.n (d i).symm)
  exact tendsto_id.congr (fun i => (e i).symm)

theorem path_limit (hl : 2 ≤ l.val) (ht : 0 < τ) (g : Prior l τ (p+2)) :
    PathLimit l τ p := by
  intro M
  obtain ⟨x,h⟩ := transition_seq hl ht M
  have t (y : ℕ → Transition l τ M) (b : Grows y) :
        YMCS.Variation.Depth.Joint (fun i => dAt p (x i).path) (fun i => dAt p (y i).path) :=
      YMCS.Variation.Depth.Joint.multi
        (path_below (x := x) (y := y) hl ht h b (g _ _ h b) p (Nat.lt_succ_self _))
  obtain ⟨T,u,_⟩ := t x h
  refine ⟨T,?_⟩
  intro y b
  obtain ⟨S,v,w⟩ := t y b
  exact (tendsto_nhds_unique v u) ▸ w

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge

namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData Continuation VacuumDensity.Mixed
open Susceptibility.SmoothedStep

/-- Common limits of the normalized Wilson action and of the local
stationary maps, at zero in every derivative order. -/
theorem classical_jets {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      Assembly.Criterion.UniformDisk l τ ∧
      ∀ p, RootGauge.FormLimit l τ p ∧ RootGauge.PathLimit l τ p := by
  obtain ⟨r,D,Z,hr,hd,hz,g⟩ := transport ht
  obtain ⟨L,a⟩ := Assembly.Criterion.unbounded Z hz
  refine ⟨max (RootGauge.threshold r Z D) (max L (max Z (2*Z^5))),fun l o hl e => ?_⟩
  obtain ⟨b,f⟩ := max_lt_iff.mp e
  obtain ⟨i,j⟩ := max_lt_iff.mp f
  obtain ⟨d,m⟩ := g l o hl
  have u := RootGauge.consequence (by omega) ht hr hz hd.le d m b
  have k := u.1 (cubic_source ht hr hz l)
  have t := u.2.1 (quartic_source ht hr hz k)
  have c := RootGauge.unique_jet (by omega) ht k (RootGauge.cubic_contraction
    (by omega) ht hr hz hd.le d m (RootGauge.both_small b).1)
  have q := RootGauge.unique_jet (by omega) ht t (RootGauge.quartic_contraction
    (by omega) ht hr hz hd.le d m c (RootGauge.both_small b).2)
  have h := Assembly.Criterion.classical (by omega) ht hr (a l i) m
    (VacuumDensity.Mixed.cubic k.across) (VacuumDensity.Mixed.quartic t.across)
  have z := RootGauge.prior_all (by omega) ht hr hz m j c q h
  exact ⟨h,fun p => ⟨RootGauge.Prior.form_limit (by omega) ht (z (p+1)),
    RootGauge.path_limit (by omega) ht (z (p+2))⟩⟩

end YMCS.Descent
