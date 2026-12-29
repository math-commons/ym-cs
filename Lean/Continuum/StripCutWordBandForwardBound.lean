import StripCutWordBandSpeedGap
/-! A unit-scale forward transition is controlled by the same one-step square at the earlier endpoint. Exclusion will retain the full exponential rate. -/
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

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}

variable {l v : ℝ}

def linkSquare (s : ℕ) (a b : ℝ) :=
  (s:ℝ)^2*a^(2*s-1)*b^(s-1)*(a-b)^2

lemma large_jump (p : 0 ≤ b) (h : b ≤ a) (r : 0 < s) :
    b^s * (a^s-b^s)^2 ≤ linkSquare s a b := by
  have x := p.trans h
  have e : a^s-b^s ≤ (s:ℝ)*a^(s-1)*(a-b) := by
    rw [← geom_sum₂_mul_of_ge h]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h)
    calc
      _ ≤ ∑ _i ∈ range s, a^(s-1) := by
        refine sum_le_sum fun i v => ?_
        have z : i ≤ s-1 := Nat.le_sub_one_of_lt (mem_range.mp v)
        apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p h _) (pow_nonneg x i))
        rw [← pow_add,Nat.add_sub_of_le z]
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have f := pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_pow_left₀ p h s)) e 2
  have y : b^s ≤ b^(s-1)*a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (pow_nonneg p (s-1)))
    rw [← pow_succ,Nat.sub_add_cancel r]
  refine (mul_le_mul y f (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [linkSquare,show 2*s-1 = (s-1)*2+1 by omega,pow_succ a ((s-1)*2),pow_mul]
  ring

lemma link_lower (x : 0 ≤ a) (y : 0 ≤ b) (h : 0 ≤ l) (p : v ≤ 1) (n : ℕ) (r : 0 < s) :
    l^n*(1-v)^2*((a^s)^n*piece l v (a^s) (b^s)) ≤
      (b^s)^n * linkSquare s a b := by
  by_cases c : b ≤ a
  · apply le_trans (tail_lower (pow_nonneg x _) (pow_nonneg y _) h p n)
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (large_jump y c r) (pow_nonneg (pow_nonneg y _) _)
  have u : v*a^s < b^s := (mul_le_of_le_one_left (pow_nonneg x _) p).trans_lt
    (pow_lt_pow_left₀ (lt_of_not_ge c) x r.ne')
  rw [piece,if_neg (fun e => u.not_ge e.2),mul_zero,mul_zero]
  unfold linkSquare
  positivity

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
