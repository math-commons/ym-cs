import LevelFaceCount
/-!
# A common coefficient for the face count and the level on every grid
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open YMCS.Torus SiteCut SiteCut.Positive
variable {B : Schedule} {s : Shape3} {r : ℝ}


theorem count_bound (B : Schedule) (j : ℕ) (z : (B.H:ℝ)^3 ≤ k) :
    (B.count j:ℝ) ≤ k * (B.ell:ℝ)^j := by
  have a : 1 ≤ (B.H:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) B.many
  have h : (B.H:ℝ) ≤ (B.H:ℝ)^3 := le_self_pow₀ a (by decide)
  rw [Schedule.count,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (h.trans z) (by positivity)

theorem fraction (g : Grid A δ k m) (j : ℕ) :
    (k:ℝ) * (m:ℝ)^j ≤ π*δ * betaAt g.scheme j := by
  have x := g.uniform
  have h : 0 < π * ratio A δ k := mul_pos Real.pi_pos
    (lt_of_lt_of_le (half_pos g.small) x.1)
  rw [betaAt,g.coupling,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← mul_div_assoc]
  exact (le_div_iff₀ h).mpr (by
    rw [mul_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left x.2 Real.pi_pos.le) (Nat.cast_nonneg _))

theorem priced (g : Grid A δ k m) (b : π*δ ≤ 1) (w : π*δ ≤ allowance r)
    (j : ℕ) :
    k ≤ betaAt g.scheme j ∧ (k:ℝ) ≤ allowance r * betaAt g.scheme j ∧
      (g.scheme.count j:ℝ) ≤ betaAt g.scheme j := by
  have h := fraction g j
  have a : 0 < betaAt g.scheme j := by
    unfold betaAt beta
    have := g.scheme.spacing_pos j
    positivity
  have u := h.trans (mul_le_of_le_one_left a.le b)
  have x : 1 ≤ (m:ℝ) := by exact_mod_cast g.dil.le
  have y : (k:ℝ) ≤ k * (m:ℝ)^j :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ x)
  exact ⟨y.trans u,(y.trans h).trans (mul_le_mul_of_nonneg_right w a.le),
    (count_bound g.scheme j g.volume).trans u⟩

#print axioms count_bound
#print axioms fraction
#print axioms priced

end YMCS.Level
