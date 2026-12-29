import SquareStretch

/-!
# Uniform contraction and explicit quadratic iteration from one square
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y R S g z t ε : ℝ} {k : ℤ} {P : Period → ℝ}

lemma twice_linear (q : x ≤ 1/14) :
    stretch (stretch x) ≤ 4*x - 29/10*x^2 := by
  unfold stretch
  linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1/10-x by linarith),sq_nonneg (x^2)]

lemma stretch_ratio (p : 0 ≤ x) (q : x ≤ 1/14) (r : y ≤ stretch (stretch x)) :
    y ≤ (21/4*x)*(1-y) := by
  have w := r.trans (twice_linear q)
  have e : (4 - 29/10*x) * (1+21/4*x) ≤ 21/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr q) (show 0 ≤ 181/10-609/40*(1/14+x) by linarith)]
  linarith only [mul_le_mul_of_nonneg_left e p,mul_le_mul_of_nonneg_right w
    (show 0 ≤ 1+21/4*x by positivity)]

lemma square_cool (a : Trace F) (h : 0 < t) (d : defect F t ≤ 1/14) :
    defect F (2*t) ≤ 441/32 * defect F t ^ 2 := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  have u := stretch_ratio (nonneg a h i i) d (widen_square a h (by linarith only [d]))
  have z := pow_le_pow_left₀ (nonneg a h j j) u 2
  rw [mul_pow] at z
  have m : 0 < 1 - loss F t (2*(2*t)) (2*(2*t)) := by
    rw [loss,miss,sub_sub_cancel]
    exact exp_pos _
  apply le_of_mul_le_mul_right _ (pow_pos m 2)
  unfold defect
  linarith only [z,sharp_loss a h j j]

theorem square_decay (a : Trace F) (h : 0 < t) (d : defect F t ≤ 1/14) (n : ℕ) :
    defect F (2^n*t) ≤ 32/441*(63/64)^(2^n:ℕ) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,pow_zero,pow_one]
    linarith only [d]
  | succ n ih =>
    have j : 0 < 2^n*t := by positivity
    have v : (63/64:ℝ)^(2^n:ℕ) ≤ 63/64 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
    have u : defect F (2^n*t) ≤ 1/14 := by linarith only [v,ih]
    rw [pow_succ',mul_assoc,pow_succ,pow_mul]
    refine (square_cool a j u).trans ?_
    have w := pow_le_pow_left₀ (nonneg a j (by positivity : 0 < 2*(2^n*t))
      (by positivity : 0 < 2*(2^n*t))) ih 2
    unfold defect
    linarith only [w]

#print axioms twice_linear
#print axioms stretch_ratio
#print axioms square_cool
#print axioms square_decay

end YMCS.Five.Exterior.Slab
