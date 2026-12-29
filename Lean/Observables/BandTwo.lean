import BandExtension

/-!
# One seed and two repeating rectangles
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

structure TwoChain (F : Box) (d : ℕ) (R : ℝ) (b₀ : ℕ → ℝ) : Prop where
  pos : 0 < R
  rank : 2 ≤ d
  start : mainCost F d R ≤ (1/16)
  nn : ∀ n, 0 ≤ b₀ n
  small : ∀ n, 64*b₀ n ≤ (1/16)
  limit : Tendsto b₀ atTop (𝓝 0)
  guard : ∀ n, Sides F d (side R n) (b₀ n)

def running (F : Box) (d : ℕ) (R : ℝ) (b₀ : ℕ → ℝ) (n : ℕ) :=
  max (mainCost F d (side R n)) (64*b₀ n)

lemma TwoChain.nn_running (u : TwoChain F d R b₀) (n : ℕ) : 0 ≤ running F d R b₀ n :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (u.nn n)).trans (le_max_right _ _)

lemma TwoChain.step (a : Trace F) (u : TwoChain F d R b₀)
    (w : running F d R b₀ n ≤ (1/16)) :
    running F d R b₀ (n+1) ≤ max (15/16*running F d R b₀ n) (64*b₀ (n+1)) := by
  rw [running,side_succ]
  exact max_le_max (rapid_step a u.rank (side_pos u.pos n) (u.guard n)
    (le_max_left _ _) (le_max_right _ _) w (u.nn_running n)) le_rfl

lemma TwoChain.cap_running (a : Trace F) (u : TwoChain F d R b₀) (n : ℕ) :
    running F d R b₀ n ≤ (1/16) := by
  induction n with
  | zero =>
    rw [running,side,pow_zero,one_mul]
    exact max_le u.start (u.small _)
  | succ n ih =>
    exact (u.step a ih).trans (max_le (by linarith only [ih]) (u.small _))

theorem TwoChain.shrink (a : Trace F) (u : TwoChain F d R b₀) (w : 0 < ε) :
    ∀ᶠ n in atTop, running F d R b₀ n ≤ ε := by
  have j : Tendsto (fun n => 64*b₀ n) atTop (𝓝 0) := by simpa using u.limit.const_mul (64:ℝ)
  obtain ⟨N,g⟩ := eventually_atTop.mp (j.eventually (gt_mem_nhds w))
  have q (n) : running F d R b₀ (N+n) ≤ max ((1/16) * (15/16)^n) ε := by
    induction n with
    | zero => simpa using (u.cap_running a N).trans (le_max_left (1/16) ε)
    | succ n ih =>
      refine (u.step a (u.cap_running a (N+n))).trans (max_le ?_ ((g _ (by omega)).le.trans
        (le_max_right _ _)))
      rw [pow_succ,← mul_assoc]
      rcases max_choice ((1/16) * (15/16)^n) ε with p|p
      · rw [p] at ih
        exact le_trans (by linarith only [ih]) (le_max_left _ _)
      rw [p] at ih
      exact le_trans (by linarith only [ih,w]) (le_max_right _ _)
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤15/16) (by norm_num)).const_mul (1/16)
  rw [mul_zero] at v
  obtain ⟨M,l⟩ := eventually_atTop.mp (v.eventually (gt_mem_nhds w))
  filter_upwards [eventually_ge_atTop (N+M)] with n i
  have j := q (n-N)
  rw [show N+(n-N)=n by omega] at j
  exact j.trans (max_le (l _ (by omega)).le le_rfl)

#print axioms TwoChain.nn_running
#print axioms TwoChain.step
#print axioms TwoChain.cap_running
#print axioms TwoChain.shrink

end YMCS.Five.Exterior.Slab.Band
