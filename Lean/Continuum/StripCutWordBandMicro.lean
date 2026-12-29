import StripCutWordBandPositive
/-! A one-link time step has a uniform transmission estimate below the cutoff in rescaled energy. -/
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

lemma transmit {q : ℝ} (p : 0 < q) (h : q ≤ 1) (s : ℕ) :
    (s:ℝ)*(1-q)*q^s ≤ 1-q^s := by
  have z : 1-q ≤ q⁻¹-1 := by
    rw [le_sub_iff_add_le,← one_div,le_div_iff₀ p]
    nlinarith only [sq_nonneg (1-q)]
  have y := one_add_mul_le_pow (show -2 ≤ q⁻¹-1 by linarith) s
  rw [add_sub_cancel,inv_pow] at y
  have b := (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg s)).trans
    (le_sub_iff_add_le'.mpr y)
  rw [le_sub_iff_add_le,← one_div,le_div_iff₀ (pow_pos p s)] at b
  linarith only [b]

lemma hold {q : ℝ} (h : q ≤ 1) (y : (s:ℝ)*(1-q) ≤ K)
    (b : 2*K ≤ (s:ℝ)) (r : 0 < s) : exp (-2*K) ≤ q^s := by
  have a : 0 < (s:ℝ) := by exact_mod_cast r
  have z : 1/2 ≤ q := by
    apply le_of_mul_le_mul_left _ a
    linarith only [y,b]
  have p : 0 < q := by linarith only [z]
  have c : q⁻¹-1 ≤ 2*(1-q) := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ p]
    nlinarith only [mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr h)]
  have u := (log_le_sub_one_of_pos (inv_pos.mpr p)).trans c
  rw [log_inv] at u
  rw [← Real.le_log_iff_exp_le (pow_pos p s),Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left u a.le,y]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
