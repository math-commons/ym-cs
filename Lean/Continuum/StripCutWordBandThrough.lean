import StripCutWordBandMicro
/-! A squared forward slope in a bounded energy range survives at two full physical time units. -/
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

lemma through {q : ℝ} (p : 0 ≤ q) (h : q ≤ 1) (y : (s:ℝ)*(1-q) ≤ K)
    (b : 2*K ≤ (s:ℝ)) (r : 0 < s) :
    ((s:ℝ)*(1-q))^2 ≤ exp (8*K) * (q^(2*s-1)*(1-q^s)^2) := by
  have w := hold h y b r
  have z : 0 < q := p.lt_of_ne fun a => by
    rw [← a,zero_pow r.ne'] at w
    exact (exp_pos _).not_ge w
  have v := transmit z h s
  have c : 0 ≤ (s:ℝ)*(1-q) := mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have u := pow_le_pow_left₀ (mul_nonneg c (pow_nonneg p s)) v 2
  rw [mul_pow] at u
  have f : exp (-(8*K)) ≤ (q^s)^4 := by
    rw [show -(8*K) = ↑(4:ℕ)*(-2*K) by norm_num; ring,exp_nat_mul (n:=4)]
    exact pow_le_pow_left₀ (exp_pos _).le w _
  rw [exp_neg] at f
  rw [← inv_mul_le_iff₀ (exp_pos (8*K))]
  apply (mul_le_mul_of_nonneg_right f (sq_nonneg _)).trans
  rw [show (q^s)^4*((s:ℝ)*(1-q))^2 =
    (q^s)^2*(((s:ℝ)*(1-q))^2*(q^s)^2) by ring]
  refine (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← pow_mul]
  exact pow_le_pow_of_le_one p h (by omega)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
