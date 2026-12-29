import FourthPhysical

/-!
# A nine-tenths purity bound gives mass above a tenth in physical units
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Fourth
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l d : ℕ} {S : ℝ}
variable {a b c e u₀ v₀ : ℝ}

open Strip.Cutoff Integrated

lemma rate_lower {m j : ℕ} (p : 0 < R) (a : 0 < y)
    (b : m*((4/3:ℝ)^n*x) ≤ j) (h : (272/100:ℝ)^j < (32/(441*y))^m) :
    x / R < rate R n y := by
  rw [rate,squareRate,div_lt_div_iff₀ p (by positivity)]
  have e : (4/3:ℝ)^n*x < log (32/(441*y)) := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) m)
    rw [← log_pow,lt_log_iff_exp_lt (by positivity)]
    have d : exp 1 ≤ 272/100 := by linarith only [Real.exp_one_lt_d9]
    have t := pow_le_pow_left₀ (exp_pos 1).le d j
    rw [← exp_nat_mul,mul_one] at t
    exact (exp_le_exp.mpr b).trans_lt (t.trans_lt h)
  linarith only [mul_lt_mul_of_pos_right e p]

lemma tenth (p : 0 < R) :
    (1/10)/R < rate R 21 (26757238836/10^30) :=
  rate_lower (m:=4) (j:=169) p (by positivity) (by norm_num) (by norm_num)

lemma endpoint (p : 0 < R) :
    (23/100000)/R < rate R 42 (104160611469/10^30) :=
  rate_lower (m:=4) (j:=163) p (by positivity) (by norm_num) (by norm_num)

theorem ninety (j : 0 < S) (c : 0 < R)
    (b : (∃ᶠ o in shapeFilter S R (2,2), 9/10 ≤ rawMoment 1 (l:ℤ) o 2) ∨
      (∃ᶠ o in base S R, 9/10 ≤ rawDouble 1 (l:ℤ) o) ∨
      PureShape l S R 2 2 (1/10)) :
    ∃ α, (1/10)/R < α ∧ Certified l α := by
  refine ⟨_,tenth c,?_⟩
  rcases b with b|b|b
  · exact at_1_10.square j c (by norm_num;exact b)
  · exact at_1_10.cubes j c (by norm_num;exact b)
  exact at_1_10.cut j c b

#print axioms rate_lower
#print axioms tenth
#print axioms endpoint
#print axioms ninety

end YMCS.Five.Exterior.Slab.Fourth
