import StripCutWordBandApplication
/-! Pointwise comparison for a compact ratio interval above a proposed decay factor. Reverse transitions have a favorable sign. -/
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
variable {q l u : ℝ}

def piece (l u a b : ℝ) := if l*a ≤ b ∧ b ≤ u*a then a^2*b else 0

lemma piece_nn (l u a : ℝ) (y : 0 ≤ b) : 0 ≤ piece l u a b := by
  unfold piece
  split <;> positivity

lemma tail_lower (x : 0 ≤ a) (y : 0 ≤ b) (h : 0 ≤ l) (p : u ≤ 1) (n : ℕ) :
    l^n * (1-u)^2 * (a^n * piece l u a b) ≤ b^(n+1)*(a-b)^2 := by
  unfold piece
  split
  · rename_i e
    have c : (1-u)*a ≤ a-b := by linarith only [e.2]
    have j := pow_le_pow_left₀ (mul_nonneg h x) e.1 n
    have k := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr p) x) c 2
    rw [pow_succ b n]
    rw [mul_pow] at j
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_right j y) k
      (sq_nonneg _) (mul_nonneg (pow_nonneg y _) y)]
  simp only [mul_zero]
  positivity

lemma tail_upper (x : 0 ≤ a) (y : 0 ≤ b) (p : 0 ≤ q) (r : q ≤ 1)
    (z : 0 ≤ ε) (n : ℕ) :
    b^(n+1)*(a-b)*(b-q*a) ≤ ε*(a^2*b^(n+1)) + a^n * piece (q+ε) (1-ε) a b := by
  have h := mul_nonneg (pow_nonneg x n) (piece_nn (q+ε) (1-ε) a y)
  have t : 0 ≤ ε*(a^2*b^(n+1)) := by positivity
  have d := mul_nonneg p x
  have k := mul_le_of_le_one_left x r
  have w := pow_nonneg y (n+1)
  rcases le_total a b with e|e
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos w
      (sub_nonpos.mpr e)) (sub_nonneg.mpr (k.trans e))).trans (add_nonneg t h)
  rcases le_total b (q*a) with f|f
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg w (sub_nonneg.mpr e))
      (sub_nonpos.mpr f)).trans (add_nonneg t h)
  have m := sub_le_self a y
  have v := (sub_le_self b d).trans e
  by_cases g : (q+ε)*a ≤ b ∧ b ≤ (1-ε)*a
  · rw [piece,if_pos g]
    have u := mul_le_mul m v (sub_nonneg.mpr f) x
    have i := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y e n)
      (mul_nonneg (sq_nonneg a) y)
    have j := mul_le_mul_of_nonneg_left u w
    rw [pow_succ b n] at j t ⊢
    linarith only [i,j,t]
  push Not at g
  by_cases j : (q+ε)*a ≤ b
  · have u := mul_le_mul (show a-b ≤ ε*a by linarith only [g j])
      v (sub_nonneg.mpr f) (mul_nonneg z x)
    linarith only [h,mul_le_mul_of_nonneg_left u w]
  have u := mul_le_mul m (show b-q*a ≤ ε*a by linarith only [j]) (sub_nonneg.mpr f) x
  linarith only [h,mul_le_mul_of_nonneg_left u w]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
