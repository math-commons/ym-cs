import StripCutWordOSRawOriginal
/-! A fixed intermediate eigenvalue-ratio band detects the forward signal and forces a second difference. No individual matrix element needs to survive the limit. -/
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

def inside (η a b : ℝ) := if η*a ≤ b ∧ b ≤ (1-η)*a then a^2*b else 0

lemma nonnegative (η a : ℝ) (y : 0 ≤ b) : 0 ≤ inside η a b := by
  unfold inside
  split <;> positivity

lemma capture (x : 0 ≤ a) (y : 0 ≤ b) (p : 0 ≤ η) (q : η ≤ 1) :
    a^2*b - b^3 ≤ inside η a b + η*a^3 + 2*η*(a^2*b) := by
  have h := nonnegative η a y
  have u : 0 ≤ 2*η*(a^2*b) := by positivity
  have v : 0 ≤ η*a^3 := by positivity
  by_cases e : η*a ≤ b
  · by_cases f : b ≤ (1-η)*a
    · rw [inside,if_pos ⟨e,f⟩]
      linarith only [u,v,pow_nonneg y 3]
    have k := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr q) x) (le_of_not_ge f) 2
    nlinarith only [h,v,mul_le_mul_of_nonneg_right k y,
      mul_nonneg (sq_nonneg (η*a)) y]
  linarith only [h,u,pow_nonneg y 3,mul_le_mul_of_nonneg_right (le_of_not_ge e) (sq_nonneg a)]

lemma force (x : 0 ≤ a) (y : 0 ≤ b) (p : 0 ≤ η) :
    η^2 * inside η a b ≤ a^2*b + b^3 - 2*(a*b^2) := by
  unfold inside
  split
  · rename_i e
    have h : η*a ≤ a-b := by linarith only [e.2]
    have u := pow_le_pow_left₀ (mul_nonneg p x) h 2
    linarith only [mul_le_mul_of_nonneg_right u y]
  linarith only [mul_nonneg (sq_nonneg (a-b)) y]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
