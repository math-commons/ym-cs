import JointShapes

/-!
# Three signed readings per doubling characterize the prescribed rank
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
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

structure JointBare (g : ℝ) (k : ℤ) (d : ℕ) (S R : ℝ) (b₀ : ℕ → ℝ) : Prop where
  pos : 0 < R
  rank : 2 ≤ d
  start : ∃ᶠ o in atShape S R (2*R) (2*R), rawCost g k d o ≤ 1/32
  nn : ∀ n, 0 ≤ b₀ n
  small : ∀ n, b₀ n ≤ 1/512
  limit : Tendsto b₀ atTop (𝓝 0)
  floor : ∀ n, let t := side R n
    ∃ᶠ o in atShape S t (2*t) (2*t), -b₀ n ≤ sample g k d o

lemma JointBare.chain (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (w : JointBare g k d S R b₀) : JointChain (Stress.rect P) d R b₀ := by
  have h := w.pos
  refine ⟨h,w.rank,le_of_tendsto_of_frequently (limit_cost p a s h
    (by positivity) (by positivity) d) w.start,w.nn,fun n =>
      by linarith only [w.small n],w.limit,?_⟩
  intro n
  exact ge_of_tendsto_of_frequently (sample_limit p a s (side_pos h n) d) (w.floor n)

theorem JointBare.clovers (s : 0 < S) (w : JointBare 1 l d S R b₀) : ∃ α, Ranked l d α := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (w.chain one_pos a s).clovers a

lemma sample_available (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (h : 0 < t) (d : ℕ) :
    ∃ᶠ o in atShape S t (2*t) (2*t), -3*error (Stress.rect P) d t ≤ sample g k d o := by
  have i := mul_pos two_pos h
  haveI : (atShape S t (2*t) (2*t)).NeBot := thermal_samples s _ (cell_live h i i)
  have u : -3*error (Stress.rect P) d t < combined (Stress.rect P) d t := by
    let f := Stress.rect P
    have j := neg_le_abs (cost f d (2*t) t (2*t))
    have k := neg_le_abs (cost f d (2*t) (2*(2*t)) t)
    unfold error combined
    linarith only [j,k,abs_nonneg (mainCost f d t),abs_nonneg (cost f d (2*t) t t),
      abs_nonneg (cost f d (2*t) (2*(2*t)) t),one_div_pos.mpr h]
  exact ((sample_limit p a s h d).eventually (lt_mem_nhds u)).frequently.mono fun _ v => v.le

theorem joint_iff (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (r : 2 ≤ d) :
    (∃ R b₀, JointBare g k d S R b₀) ↔
      ∃ R z, 0 < R ∧ Uniform (box P R) z (log d) := by
  constructor
  · rintro ⟨R,b,u⟩
    obtain ⟨L,x,v⟩ := (u.chain p a s).chain (raw_trace p a)
    have q := v.stable p a 0
    rwa [show slide P 0 = P by funext x; simp [slide]] at q
  rintro ⟨R,z,h,v⟩
  have q := error_tends h v
  obtain ⟨L,c⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (q.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1536))))
  obtain ⟨b,w⟩ := c L le_rfl
  have m (n) : L ≤ side L n :=
    le_mul_of_one_le_left b.le (one_le_pow₀ (by norm_num))
  refine ⟨L,fun n => 3*error (Stress.rect P) d (side L n),b,r,?_,
    fun n => mul_nonneg (by norm_num) ((abs_nonneg _).trans (error_ge (side_pos b n) d _)),
    fun n => by linarith only [(c _ (m n)).2],?_,?_⟩
  · have i := mul_pos two_pos b
    haveI : (atShape S L (2*L) (2*L)).NeBot := thermal_samples s _ (cell_live b i i)
    have j := lt_of_le_of_lt ((le_abs_self _).trans (error_ge b d (Stress.rect P)))
      (w.trans (by norm_num : (1:ℝ)/1536 < 1/32))
    exact ((limit_cost p a s b i i d).eventually (gt_mem_nhds j)).frequently.mono
      fun _ u => u.le
  · simpa [Function.comp_def] using (q.comp (side_top b)).const_mul 3
  intro n
  simpa only [neg_mul] using sample_available p a s (side_pos b n) d

#print axioms JointBare.chain
#print axioms JointBare.clovers
#print axioms sample_available
#print axioms joint_iff

end YMCS.Five.Exterior.Slab.Band
