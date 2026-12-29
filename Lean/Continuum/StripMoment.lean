import StripExclusion
/-! A first-moment witness can use any nonnegative subweight of the squared strip entries. Its second moment controls the loss at short times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {A W : ℕ × ℕ → ℝ} {E : ℕ → ℝ} {d : ℕ} {m B D H V α : ℝ}

lemma quadratic_upper (p : 0 ≤ x) : exp (-x) ≤ 1-x+x^2/2 := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have q : 0 ≤ 1-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg p) q)
  nlinarith only [sq_nonneg (x^2)]

def first (W : ℕ × ℕ → ℝ) (E : ℕ → ℝ) (i : ℕ × ℕ) := W i * E i.2
def second (W : ℕ × ℕ → ℝ) (E : ℕ → ℝ) (i : ℕ × ℕ) := W i * E i.2 ^ 2

lemma partial_power (a : 0 ≤ x) (b : 0 ≤ y) (c : y ≤ t) :
    t * exp (-x) ≤ t - x*y + x^2/2*y := by
  linarith only [mul_le_mul_of_nonneg_right (quadratic_upper a) b,
    mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr
      (exp_le_one_iff.mpr (neg_nonpos.mpr a)))]

lemma moment_term (p : 0 ≤ s) (a : ∀ i, 0 ≤ W i) (b : ∀ i, W i ≤ A i)
    (e : ∀ i, 0 ≤ E i) (k : banded E d δ m) (i : ℕ × ℕ) :
    term A E s i ≤ bad A E d s i + exp (s*δ) *
      (A i - s*first W E i + s^2/2*second W E i) := by
  have l : A i * exp (-(s*E i.2)) ≤ A i - s*first W E i + s^2/2*second W E i := by
    unfold first second
    linarith only [partial_power (mul_nonneg p (e i.2)) (a i) (b i)]
  rw [bad]
  split
  next =>
    exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le
      ((mul_nonneg ((a i).trans (b i)) (exp_pos _).le).trans l))
  next u =>
    rw [zero_add,term,show -s*(E i.2-E i.1) = s*E i.1 + -(s*E i.2) by ring,
      exp_add,mul_left_comm]
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (abs_le.mp (k.1 i.1 (lt_of_not_ge u))).2 p)) l
      (mul_nonneg ((a i).trans (b i)) (exp_pos _).le) (exp_pos _).le

structure Moment (A : ℕ × ℕ → ℝ) (E : ℕ → ℝ) (α B : ℝ) : Prop where
  witness : ∃ (W : ℕ × ℕ → ℝ) (x y : ℝ), (∀ i, 0 ≤ W i) ∧ (∀ i, W i ≤ A i) ∧
    HasSum (first W E) x ∧ HasSum (second W E) y ∧ α ≤ x ∧ y ≤ B

theorem Moment.estimate (w : Moment A E α B) (p : 0 ≤ s) (e : ∀ i, 0 ≤ E i)
    (k : banded E d δ m) (a : HasSum A H) (l : HasSum (term A E s) D)
    (v : HasSum (bad A E d s) V) :
    D ≤ V + exp (s*δ) * (H - s*α + s^2/2*B) := by
  obtain ⟨W,x,y,f,g,i,j,h,u⟩ := w.witness
  have t := ((a.sub (i.mul_left s)).add (j.mul_left (s^2/2))).mul_left (exp (s*δ))
  refine (hasSum_le (moment_term p f g e k) l (v.add t)).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left h p) _)
      (mul_le_mul_of_nonneg_left u (by positivity))) (exp_pos _).le) _

end Strip

end Exterior
end YMCS.Five
end
