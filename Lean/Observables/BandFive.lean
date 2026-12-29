import BandConvex

/-!
# One upper measurement plus three one-sided comparisons imply the asymptotic five-box test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}

lemma five_fit (a : Trace (Stress.rect P)) (p : 0 < d) (h : 0 < t)
    (u : Edges (Stress.rect P) d t e) (v : Edges (Stress.rect P) d (2*t) e)
    (r : Guards (Stress.rect P) d t b) (l : b ≤ e) :
    delta (box P t) ≤ 14*e ∧ |logB (box P t) - log d| ≤ e := by
  obtain ⟨z,y,w⟩ := outer_logs a p h u v r l
  have f := (abs_le.mp (u.anchor_fit a p h).2.2).1
  have c := cubic_third a h
  have g := log_middle a h p u z
  simp only [delta,logB,box,one_mul]
  unfold anchor Stress.rect at f z y w
  unfold Stress.rect at c g
  exact ⟨by linarith only [c,f,z,y,w],g⟩

lemma Chain.fit (a : Trace (Stress.rect P)) (u : Chain (Stress.rect P) d R b₀)
    (p : 0 < ε) :
    ∀ᶠ n in atTop, delta (box P (side R n)) < ε ∧
      |logB (box P (side R n)) - log d| < ε := by
  let e := min (ε/15) cap
  have m : 0 < e := lt_min (by positivity) (by norm_num [cap])
  have q := u.eventual_edges a m (min_le_right _ _)
  filter_upwards [q,(tendsto_add_atTop_nat 1).eventually q,
    u.limit.eventually (gt_mem_nhds m)] with n j k w
  change Edges _ _ (side R (n+1)) _ at k
  rw [side_succ] at k
  have s := five_fit a u.rank (side_pos u.pos n) j k (u.guard n) w.le
  have z : e ≤ ε/15 := min_le_left _ _
  exact ⟨by linarith only [s.1,z,p],by linarith only [s.2,z,p]⟩

lemma raw_trace (p : 0 < g) (a : Candidate g k P) : Trace (Stress.rect P) := by
  have v := unpriced p a one_pos
  rwa [show Stress.rect P = box P 1 by funext t x y; simp [box,Stress.rect]]

theorem Chain.diagnostics (p : 0 < g) (a : Candidate g k P)
    (u : Chain (Stress.rect P) d R b₀) :
    Tendsto (fun n => delta (box P (side R n))) atTop (𝓝 0) ∧
    Tendsto (fun n => logB (box P (side R n))) atTop (𝓝 (log d)) := by
  have q := raw_trace p a
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro w i
    filter_upwards [u.fit q i] with n v
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (unpriced p a (side_pos u.pos n)).curved.nonneg]
    exact v.1
  apply Metric.tendsto_nhds.mpr
  intro w i
  filter_upwards [u.fit q i] with n v
  rw [Real.dist_eq]
  exact v.2

#print axioms five_fit
#print axioms Chain.fit
#print axioms raw_trace
#print axioms Chain.diagnostics

end YMCS.Five.Exterior.Slab.Band
