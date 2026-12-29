import SplitScale

/-!
# Repeating the split estimate with a smaller tolerance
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

lemma Stair.first (v : Stair F d t J ε) : Sides F d t (ε^2/64) := by
  simpa only [side,pow_zero,one_mul,toleranceAt_zero] using v.guard 0

lemma Stair.upper (v : Stair F d t J ε) (a : Trace F) :
    middleCost F d t ≤ 5*ε^2 ∧ finalCost F d t ≤ 5*ε^2 ∧
    mainCost F d (2*t) ≤ 15*(ε^2)^2 :=
  widths a v.rank v.pos v.first v.seed v.tiny (sq_nonneg _)

lemma Stair.lower (v : Stair F d t J ε) (a : Trace F) :
    -(5/2)*ε^2 ≤ cost F d (2*t) (2*t) (2*t) ∧
    -(5/2)*ε^2 ≤ cost F d (2*t) (2*t) (2*(2*t)) ∧
    -(5/2)*ε^2 ≤ cost F d (2*t) (2*(2*t)) (2*(2*t)) := by
  have g := v.guard (0+1)
  have k := v.guard (0+1+1)
  rw [side_succ,side,pow_zero,one_mul] at g
  rw [side_succ,side_succ,side,pow_zero,one_mul] at k
  obtain ⟨g₁,g₂⟩ := toleranceAt_bound v.growth v.budget 1
  obtain ⟨k₁,k₂⟩ := toleranceAt_bound v.growth v.budget 2
  exact floors a v.pos v.first g k v.seed
    (pow_le_pow_left₀ g₁.le g₂ 2) (pow_le_pow_left₀ k₁.le k₂ 2) (sq_nonneg _)

theorem Stair.next (v : Stair F d t J ε) (a : Trace F) :
    Stair F d (2*t) J (ε/(4*J^3)) := by
  have j := v.growth
  have i := one_le_pow₀ (n:=3) j
  have o : 0 < J := zero_lt_one.trans_le j
  have p := v.budget
  refine ⟨v.rank,mul_pos two_pos v.pos,j,v.overhead,by positivity,?_,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [v.small,i]
  · refine (v.upper a).2.2.trans ?_
    rw [div_pow,le_div_iff₀ (by positivity)]
    have q := pow_le_pow_left₀ (by positivity) v.small 2
    linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg ε),sq_nonneg ε]
  intro n
  have h := v.guard (n+1)
  rw [toleranceAt_succ,side,pow_succ,mul_assoc] at h
  exact h

#print axioms Stair.first
#print axioms Stair.upper
#print axioms Stair.lower
#print axioms Stair.next

end YMCS.Five.Exterior.Slab.Band
