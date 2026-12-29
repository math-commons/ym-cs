import StripCutWordBandBOne
/-! The microscopic slope dominates the full unit drop in both time directions. No assumption on the second difference is needed. -/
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

lemma early_ratio {q : ℝ} (p : 0 ≤ q) (s : ℕ) :
    q^(s-1)*(1-q^s) ≤ s*(1-q) := by
  have h := one_add_mul_le_pow (show -2 ≤ q-1 by linarith) s
  rw [add_sub_cancel] at h
  refine le_trans (b := 1-q^s) ?_ (by linarith only [h])
  rcases le_total q 1 with v|v
  · exact mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ p v)) (pow_le_one₀ p v)
  have a := one_le_pow₀ v (n:=s-1)
  have b := one_le_pow₀ v (n:=s)
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

lemma early_point (p : 0 ≤ a) (y : 0 ≤ b) (r : 0 < s) :
    oneEdge s (s-1) a b - oneEdge s (2*s-1) a b ≤
      s*(oneEdge s 0 a b - oneEdge s 1 a b) := by
  rcases p.eq_or_lt with j|z
  · simp [← j,oneEdge,show 4*s-1-(s-1) ≠ 0 by omega,
      show 4*s-1-(2*s-1) ≠ 0 by omega,
      show 4*s-1 ≠ 0 by omega,show 4*s-1-1 ≠ 0 by omega]
  rw [edge_ratio z (t:=0) (s:=s) (by omega),edge_ratio z (t:=1) (s:=s) (by omega),
    edge_ratio z (t:=s-1) (s:=s) (by omega),edge_ratio z (t:=2*s-1) (s:=s) (by omega),
    pow_zero,pow_one,show 2*s-1 = s-1+s by omega,pow_add]
  linarith only [mul_le_mul_of_nonneg_left (early_ratio (div_nonneg y p) s)
    (pow_nonneg p (4*s-1))]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
