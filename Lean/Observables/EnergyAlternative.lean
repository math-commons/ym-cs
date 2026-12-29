import EnergyMoment

/-!
# An active gapped semigroup with the two-copy property has no positive spectral floor
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

open CommonTime (excited Active Gap)
open FiniteRead.Fusion (High small_vector)
variable {ε : ℝ}

def Doubles (A : CommonTime.Flow E) :=
  ∀ t : ℝ≥0, ∀ c : ℝ, c ≤ 1 → Lower A t c → Lower A (t+t) c

lemma Doubles.repeat_floor (u : Doubles A) (h : Lower A t c) (v : c ≤ 1)
    (n : ℕ) : Lower A (2^n*t) c := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_assoc,two_mul]
    exact u _ _ v ih

lemma floor_decay (b : Active A) (a : Gap A μ) (h : Lower A t c) :
    c ≤ exp (-(t:ℝ)*μ) := by
  obtain ⟨x,y,v⟩ := b
  have w := (h x).trans ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (a _ y t) (norm_nonneg _))))
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr v) 2)
  exact w.trans_eq (by ring)

theorem Doubles.no_lower (u : Doubles A) (b : Active A) (p : 0 < μ) (a : Gap A μ)
    (i : 0 < t) (j : 0 < c) (e : c ≤ 1) : ¬ Lower A t c := by
  intro h
  have q : 0 < (t:ℝ)*μ := mul_pos i p
  obtain ⟨n,m⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually
    (eventually_gt_atTop (-log c / ((t:ℝ)*μ)))).exists
  have d := floor_decay b a (u.repeat_floor h e n)
  push_cast at d
  rw [div_lt_iff₀ q] at m
  have z : -(2^n*(t:ℝ))*μ < log c := by linarith only [m]
  exact d.not_gt ((lt_log_iff_exp_lt j).mp z)

lemma twice (A : CommonTime.Flow E) (t : ℝ≥0) (x : E) :
    (⟪x,A.T (t+t) x⟫_ℂ).re = ‖A.T t x‖^2 := by
  rw [A.law,← A.symm]
  exact gram_self (fun _ => A.T t x) 0

lemma to_excited (i : ‖A.T t x‖ < (1/2:ℝ)*‖x‖) (j : ‖A.T t x‖ < ε/4*‖x‖)
    (e : 0 < ε) : ∃ y, excited A y ∧ ‖y‖ = 1 ∧ ‖A.T t y‖ < ε := by
  have h : excited A (x - A.T t x) := by
    intro z a
    rw [_root_.inner_sub_right,← A.symm,a t,sub_self]
  refine small_vector h e ?_
  rw [map_sub]
  refine (norm_sub_le _ _).trans_lt ?_
  have w := norm_sub_norm_le x (A.T t x)
  nlinarith only [j,A.contract t (A.T t x),mul_lt_mul_of_pos_right i e,
    mul_le_mul_of_nonneg_right w e.le]

theorem Doubles.high (u : Doubles A) (b : Active A) (p : 0 < μ) (a : Gap A μ) : High A := by
  intro t i ε e
  let q := min (1/2:ℝ) (ε/4)
  have j : 0 < q := by unfold q;positivity
  have k : q ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have m := u.no_lower b p a (add_pos i i) (pow_pos j 2) (pow_le_one₀ j.le k)
  unfold Lower at m
  push Not at m
  obtain ⟨x,v⟩ := m
  rw [twice,← mul_pow] at v
  have w := lt_of_not_ge fun y => v.not_ge (pow_le_pow_left₀ (mul_nonneg j.le (norm_nonneg x)) y 2)
  exact to_excited (w.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
    (w.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))) e

#print axioms Doubles.repeat_floor
#print axioms floor_decay
#print axioms Doubles.no_lower
#print axioms twice
#print axioms to_excited
#print axioms Doubles.high

end YMCS.Marked.InfiniteBox.Doubling
