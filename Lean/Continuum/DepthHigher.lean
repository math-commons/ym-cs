import DepthSmooth

/-! Geometric contraction after accounting for the site count.
The number of backward steps is arbitrary, the output shape fixed. -/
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

lemma factor_small (l : ℕ+) (hz : 0 ≤ Z) (z : max Z (2*Z^5) < l.val) (hp : 5 ≤ p) :
    (l.val:ℝ)^4 * (Z/l.val)^p ≤ 1/2 := by
  obtain ⟨a,b⟩ := max_lt_iff.mp z
  have e : Z/l.val ≤ 1 := (div_le_one (by positivity)).mpr a.le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) e hp)
    (by positivity : (0:ℝ) ≤ (l.val:ℝ)^4)).trans ?_
  field_simp
  linarith

theorem higher_shrink (hl : 2 ≤ l.val) (ht : 0 < τ) (hr : 0 < r) (hz : 0 ≤ Z)
    (m : Smooth l τ r (Z/l.val)) (z : max Z (2*Z^5) < l.val) (hp : 5 ≤ p)
    (g : Prior l τ p) (k : PerSite l τ p)
    {T U : FormAt M p} (t : Cluster l τ T) (u : Cluster l τ U) : T = U := by
  obtain ⟨K,b,d⟩ := k
  have c : PerSite l τ p := ⟨K,b,d⟩
  have step (n : ℕ) : ∀ {N : Shape} {A B : FormAt N p}, Cluster l τ A → Cluster l τ B →
      ‖A-B‖ ≤ sites N * ((1/2:ℝ)^n * (K+K)) := by
    induction n with
    | zero =>
      rintro N A B ⟨x,_,a⟩ ⟨y,_,e⟩
      have r := le_of_tendsto a.norm (Eventually.of_forall fun i => d (x i))
      have s := le_of_tendsto e.norm (Eventually.of_forall fun i => d (y i))
      rw [pow_zero,one_mul,mul_add]
      exact (norm_sub_le _ _).trans (add_le_add r s)
    | succ n ih =>
      intro N A B a e
      obtain ⟨A',x,f,h⟩ := a.predecessor c
      obtain ⟨B',y,i,j⟩ := e.predecessor c
      refine (higher_contract (x := x) (y := y) hl ht hr hz m (by omega) g f i h j).trans ?_
      have o := ih (show Cluster l τ A' from ⟨_,h⟩) (show Cluster l τ B' from ⟨_,j⟩)
      rw [sites_fine] at o
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right o (by positivity))
        (by positivity : (0:ℝ) ≤ l.val)).trans ?_
      have s := sites_pos N
      have r := mul_le_mul_of_nonneg_right (factor_small l hz z hp)
        (by positivity : 0 ≤ sites N * ((1/2:ℝ)^n * (K+K)))
      rw [pow_succ]
      convert r using 1 <;> ring
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (K+K)).const_mul (sites M)
  rw [zero_mul,mul_zero] at lim
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto lim
    (Eventually.of_forall fun n => step n t u)))

def FormLimit (l : ℕ+) (τ : ℝ) (p : ℕ) :=
  ∀ M : Shape, ∃ T : FormAt M p, ∀ x : ℕ → HistoryAt l τ M,
    Tendsto (fun i => (x i).n) atTop atTop → Reaches x T

theorem higher_limit (hl : 2 ≤ l.val) (ht : 0 < τ) (hr : 0 < r) (hz : 0 ≤ Z)
    (m : Smooth l τ r (Z/l.val)) (z : max Z (2*Z^5) < l.val) (hp : 5 ≤ p)
    (g : Prior l τ p) (k : PerSite l τ p) : FormLimit l τ p := by
  intro M
  obtain ⟨x,d⟩ := HistoryAt.example_seq hl ht M
  obtain ⟨T,φ,_,u⟩ := select_form k x d
  refine ⟨T,fun y t => ⟨t,?_⟩⟩
  by_contra bad
  rw [Metric.tendsto_nhds] at bad
  push Not at bad
  obtain ⟨ε,e,f⟩ := bad
  obtain ⟨j,w,r⟩ := exists_seq_forall_of_frequently f
  obtain ⟨S,ψ,_,v⟩ := select_form k (y ∘ j) (t.comp w)
  have q := higher_shrink hl ht hr hz m z hp g k (show Cluster l τ S from ⟨_,v⟩) ⟨_,u⟩
  subst S
  obtain ⟨i,h⟩ := (Metric.tendsto_nhds.mp v.2 ε e).exists
  exact (r (ψ i)).not_gt h

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
