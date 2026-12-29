import RankIff
/-! Compare two translated strip forms. The low-low terms may grow in time when the initial level lies above the intermediate level. -/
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

variable {A : ℕ × ℕ → ℝ} {E : ℕ → ℝ} {d : ℕ} {a u m : ℝ}

def term (A : ℕ × ℕ → ℝ) (E : ℕ → ℝ) (s : ℝ) (i : ℕ × ℕ) :=
  A i * exp (-s*(E i.2-E i.1))

def bad (A : ℕ × ℕ → ℝ) (E : ℕ → ℝ) (d : ℕ) (s : ℝ) (i : ℕ × ℕ) :=
  if d ≤ i.1 then term A E s i else 0

def banded (E : ℕ → ℝ) (d : ℕ) (δ m : ℝ) :=
  (∀ i < d, |E i| ≤ δ) ∧ ∀ i, d ≤ i → m ≤ E i

def bound (s u δ m : ℝ) := 2*(u-s)*δ + exp (-s*(m-δ))

lemma short_change (p : 0 ≤ s) (q : s ≤ u) (h : a ≤ 2*δ) (b : 0 ≤ δ) :
    exp (-s*a) - exp (-u*a) ≤ 2*(u-s)*δ := by
  rcases le_total a 0 with v|v
  · have e : exp (-s*a) ≤ exp (-u*a) := exp_le_exp.mpr (by nlinarith)
    exact (sub_nonpos.mpr e).trans (by have := sub_nonneg.mpr q; positivity)
  have g : exp (-s*a) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have r := mul_le_mul_of_nonneg_left (show 1-exp (-(u-s)*a) ≤ (u-s)*a by
    linarith only [add_one_le_exp (-(u-s)*a)]) (exp_pos (-s*a)).le
  rw [mul_sub,mul_one,← exp_add,show -s*a + -(u-s)*a = -u*a by ring] at r
  exact (r.trans (mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr q) v) g)).trans
    (by linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr q)])

lemma term_change (nn : ∀ i, 0 ≤ A i) (v : banded E d δ m)
    (p : 0 ≤ s) (q : s ≤ u) (b : 0 ≤ δ) (i : ℕ × ℕ) :
    term A E s i - term A E u i ≤ bad A E d s i + bound s u δ m * A i := by
  have g := sub_nonneg.mpr q
  have k : 0 ≤ 2*(u-s)*δ := by positivity
  have l := exp_pos (-s*(m-δ))
  have t := nn i
  rw [bad]
  split
  next e =>
    have r : 0 ≤ term A E u i := mul_nonneg t (exp_pos _).le
    exact (sub_le_self _ r).trans (le_add_of_nonneg_right (mul_nonneg (add_nonneg k l.le) t))
  next e =>
    have x := abs_le.mp (v.1 _ (lt_of_not_ge e))
    rw [zero_add,mul_comm (bound _ _ _ _),term,term,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ t
    unfold bound
    rcases lt_or_ge i.2 d with a|a
    · exact (short_change p q (by linarith [abs_le.mp (v.1 _ a)] :
        E i.2 - E i.1 ≤ 2*δ) b).trans (le_add_of_nonneg_right l.le)
    have j := exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (show m-δ ≤ E i.2-E i.1 by linarith [v.2 _ a]) (neg_nonpos.mpr p))
    exact ((sub_le_self _ (exp_pos _).le).trans j).trans (le_add_of_nonneg_left k)

theorem difference (nn : ∀ i, 0 ≤ A i) (v : banded E d δ m)
    (p : 0 ≤ s) (q : s ≤ u) (b : 0 ≤ δ)
    {B D H V : ℝ} (h : HasSum A B) (l : HasSum (term A E s) D)
    (r : HasSum (term A E u) H) (w : HasSum (bad A E d s) V) :
    D - H ≤ V + bound s u δ m * B :=
  hasSum_le (term_change nn v p q b) (l.sub r) (w.add (h.mul_left _))

end Strip

end Exterior
end YMCS.Five
end
