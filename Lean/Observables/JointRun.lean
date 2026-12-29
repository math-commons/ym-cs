import JointRapid

/-!
# Convergence from one signed lower bound per dyadic scale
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

structure JointChain (F : Box) (d : ℕ) (R : ℝ) (b₀ : ℕ → ℝ) : Prop where
  pos : 0 < R
  rank : 2 ≤ d
  start : mainCost F d R ≤ (1/32)
  nn : ∀ n, 0 ≤ b₀ n
  small : ∀ n, 16*b₀ n ≤ (1/32)
  limit : Tendsto b₀ atTop (𝓝 0)
  guard : ∀ n, -b₀ n ≤ combined F d (side R n)

def jointMajor (F : Box) (d : ℕ) (R : ℝ) (b₀ : ℕ → ℝ) (n : ℕ) :=
  max (mainCost F d (side R n)) (16*b₀ n)

lemma JointChain.nn_jointMajor (u : JointChain F d R b₀) (n : ℕ) : 0 ≤ jointMajor F d R b₀ n :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (u.nn n)).trans (le_max_right _ _)

lemma JointChain.step (a : Trace F) (u : JointChain F d R b₀)
    (w : jointMajor F d R b₀ n ≤ (1/32)) :
    jointMajor F d R b₀ (n+1) ≤ max (15/16*jointMajor F d R b₀ n) (16*b₀ (n+1)) := by
  rw [jointMajor,side_succ]
  exact max_le_max (combined_step a u.rank (side_pos u.pos n) (u.guard n)
    (le_max_left _ _) (le_max_right _ _) w (u.nn_jointMajor n)) le_rfl

lemma JointChain.cap_jointMajor (a : Trace F) (u : JointChain F d R b₀) (n : ℕ) :
    jointMajor F d R b₀ n ≤ (1/32) := by
  induction n with
  | zero =>
    rw [jointMajor,side,pow_zero,one_mul]
    exact max_le u.start (u.small _)
  | succ n ih =>
    exact (u.step a ih).trans (max_le (by linarith only [ih]) (u.small _))

theorem JointChain.shrink (a : Trace F) (u : JointChain F d R b₀) (w : 0 < ε) :
    ∀ᶠ n in atTop, jointMajor F d R b₀ n ≤ ε := by
  have j : Tendsto (fun n => 16*b₀ n) atTop (𝓝 0) := by simpa using u.limit.const_mul (16:ℝ)
  obtain ⟨N,g⟩ := eventually_atTop.mp (j.eventually (gt_mem_nhds w))
  have q (n) : jointMajor F d R b₀ (N+n) ≤ max ((1/32) * (15/16)^n) ε := by
    induction n with
    | zero => simpa using (u.cap_jointMajor a N).trans (le_max_left (1/32) ε)
    | succ n ih =>
      refine (u.step a (u.cap_jointMajor a (N+n))).trans (max_le ?_ ((g _ (by omega)).le.trans
        (le_max_right _ _)))
      rw [pow_succ,← mul_assoc]
      rcases max_choice ((1/32) * (15/16)^n) ε with p|p
      · rw [p] at ih
        exact le_trans (by linarith only [ih]) (le_max_left _ _)
      rw [p] at ih
      exact le_trans (by linarith only [ih,w]) (le_max_right _ _)
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤15/16) (by norm_num)).const_mul (1/32)
  rw [mul_zero] at v
  obtain ⟨M,l⟩ := eventually_atTop.mp (v.eventually (gt_mem_nhds w))
  filter_upwards [eventually_ge_atTop (N+M)] with n i
  have j := q (n-N)
  rw [show N+(n-N)=n by omega] at j
  exact j.trans (max_le (l _ (by omega)).le le_rfl)

#print axioms JointChain.nn_jointMajor
#print axioms JointChain.step
#print axioms JointChain.cap_jointMajor
#print axioms JointChain.shrink

end YMCS.Five.Exterior.Slab.Band
