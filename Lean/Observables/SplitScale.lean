import SplitCosts

/-!
# A geometric tolerance for the two lower count tests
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
variable {u J : ℝ}

def toleranceAt (J ε : ℝ) (n : ℕ) := ε*(1/(4*J^3))^n

lemma toleranceAt_zero (J ε : ℝ) : toleranceAt J ε 0 = ε := by simp [toleranceAt]

lemma toleranceAt_succ (J ε : ℝ) (n : ℕ) :
    toleranceAt J ε (n+1) = toleranceAt J (ε/(4*J^3)) n := by
  unfold toleranceAt
  rw [pow_succ]
  ring

lemma toleranceAt_bound (j : 1 ≤ J) (p : 0 < ε) (n : ℕ) :
    0 < toleranceAt J ε n ∧ toleranceAt J ε n ≤ ε := by
  have i : 1 ≤ J^3 := one_le_pow₀ j
  have k : 0 < J := by linarith only [j]
  refine ⟨by unfold toleranceAt; positivity, mul_le_of_le_one_right p.le ?_⟩
  exact pow_le_one₀ (by positivity) (by rw [div_le_iff₀ (by positivity)];linarith only [i])

lemma toleranceAt_limit (j : 1 ≤ J) (ε : ℝ) :
    Tendsto (fun n => toleranceAt J ε n ^ 2 / 64) atTop (𝓝 0) := by
  have i : 1 ≤ J^3 := one_le_pow₀ j
  have k : 0 < J := by linarith only [j]
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1/(4*J^3) by positivity)
    (by rw [div_lt_iff₀ (by positivity)];linarith only [i])).const_mul ε
  simpa [toleranceAt] using ((v.pow 2).div_const 64)

structure Stair (F : Box) (d : ℕ) (t J ε : ℝ) : Prop where
  rank : 2 ≤ d
  pos : 0 < t
  growth : 1 ≤ J
  overhead : 129*(d:ℝ)/128 ≤ J^8
  budget : 0 < ε
  small : 32*J^3*ε ≤ 1
  seed : mainCost F d t ≤ ε^2
  guard : ∀ n, Sides F d (side t n) (toleranceAt J ε n ^ 2 / 64)

lemma Stair.tiny (v : Stair F d t J ε) : ε^2 ≤ 1/1024 := by
  have i : 1 ≤ J^3 := one_le_pow₀ v.growth
  have k : ε ≤ 1/32 := by linarith only [v.small,mul_le_mul_of_nonneg_right i v.budget.le]
  exact (pow_le_pow_left₀ v.budget.le k 2).trans (by norm_num)

theorem Stair.chain (v : Stair F d t J ε) :
    TwoChain F d t (fun n => toleranceAt J ε n ^ 2/64) := by
  refine ⟨v.pos,v.rank,v.seed.trans (v.tiny.trans (by norm_num)),fun _ => by positivity,
    fun n => ?_, toleranceAt_limit v.growth ε, v.guard⟩
  obtain ⟨h,w⟩ := toleranceAt_bound v.growth v.budget n
  linarith only [pow_le_pow_left₀ h.le w 2,v.tiny]

#print axioms toleranceAt_zero
#print axioms toleranceAt_succ
#print axioms toleranceAt_bound
#print axioms toleranceAt_limit
#print axioms Stair.tiny
#print axioms Stair.chain

end YMCS.Five.Exterior.Slab.Band
