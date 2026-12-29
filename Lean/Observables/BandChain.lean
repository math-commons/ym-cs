import BandStep

/-!
# The one-sided errors may tend to zero arbitrarily slowly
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

structure Chain (F : Box) (d : ℕ) (R : ℝ) (b₀ : ℕ → ℝ) : Prop where
  pos : 0 < R
  rank : 0 < d
  start : mainCost F d R ≤ cap
  nn : ∀ n, 0 ≤ b₀ n
  small : ∀ n, b₀ n ≤ cap
  limit : Tendsto b₀ atTop (𝓝 0)
  guard : ∀ n, Guards F d (side R n) (b₀ n)

def bound (F : Box) (d : ℕ) (R : ℝ) (b₀ : ℕ → ℝ) (n : ℕ) :=
  max (mainCost F d (side R n)) (b₀ n)

lemma Chain.nn_bound (u : Chain F d R b₀) (n : ℕ) : 0 ≤ bound F d R b₀ n :=
  (u.nn n).trans (le_max_right _ _)

lemma Chain.step (a : Trace F) (u : Chain F d R b₀)
    (w : bound F d R b₀ n ≤ cap) :
    bound F d R b₀ (n+1) ≤ max (bound F d R b₀ n/2) (b₀ (n+1)) := by
  rw [bound,side_succ]
  exact max_le_max (step_main a u.rank (side_pos u.pos n) (u.guard n)
    (le_max_left _ _) (le_max_right _ _) w (u.nn_bound n)) le_rfl

lemma Chain.cap_bound (a : Trace F) (u : Chain F d R b₀) (n : ℕ) :
    bound F d R b₀ n ≤ cap := by
  induction n with
  | zero =>
    rw [bound,side,pow_zero,one_mul]
    exact max_le u.start (u.small _)
  | succ n ih =>
    exact (u.step a ih).trans (max_le ((half_le_self (u.nn_bound n)).trans ih) (u.small _))

theorem Chain.shrink (a : Trace F) (u : Chain F d R b₀) (w : 0 < ε) :
    ∀ᶠ n in atTop, bound F d R b₀ n ≤ ε := by
  obtain ⟨N,g⟩ := eventually_atTop.mp (u.limit.eventually (gt_mem_nhds w))
  have q (n) : bound F d R b₀ (N+n) ≤ max (cap * (1/2)^n) ε := by
    induction n with
    | zero => simpa using (u.cap_bound a N).trans (le_max_left cap ε)
    | succ n ih =>
      refine (u.step a (u.cap_bound a (N+n))).trans (max_le ?_ ((g _ (by omega)).le.trans
        (le_max_right _ _)))
      rw [pow_succ,← mul_assoc]
      rcases max_choice (cap * (1/2)^n) ε with p|p
      · rw [p] at ih
        exact le_trans (by linarith only [ih]) (le_max_left _ _)
      rw [p] at ih
      exact le_trans (by linarith only [ih,w]) (le_max_right _ _)
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)).const_mul cap
  rw [mul_zero] at v
  obtain ⟨M,l⟩ := eventually_atTop.mp (v.eventually (gt_mem_nhds w))
  filter_upwards [eventually_ge_atTop (N+M)] with n i
  have j := q (n-N)
  rw [show N+(n-N)=n by omega] at j
  exact j.trans (max_le (l _ (by omega)).le le_rfl)

#print axioms Chain.nn_bound
#print axioms Chain.step
#print axioms Chain.cap_bound
#print axioms Chain.shrink

end YMCS.Five.Exterior.Slab.Band
