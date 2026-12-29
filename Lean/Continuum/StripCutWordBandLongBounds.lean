import StripCutWordBandLong
/-! Compare the ratio defect and curvature at shifted times with a fixed earlier band weight. Uniform constants do not depend on the number of transfer states. -/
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
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

variable {q l v : ℝ}

theorem Frame.lower_piece (e : Frame β k j u H P) (p : 0 ≤ β)
    (h : 0 ≤ l) (b : v ≤ 1) (m n s r : ℕ) :
    l^r*(1-v)^2 * sector H P d (m+r*s) n s l v ≤
    poly β k j u m (n+r*s) s 2 1 + poly β k j u m (n+r*s) s 0 3 -
      2*poly β k j u m (n+r*s) s 1 2 := by
  rw [e.shift _ _ _ _ 2 1 rfl,e.shift _ _ _ _ 0 3 rfl,e.shift _ _ _ _ 1 2 rfl,
    sector,shift_left,← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div]
  refine div_le_div_of_nonneg_right ?_ (e.pos p _ _ _).le
  simp only [total,mixPower,pow_zero,pow_one,one_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have z := tail_lower (power_nn (s := s) i) (power_nn (s := s) j) h b r
  rw [pow_succ _ r] at z
  linarith only [mul_le_mul_of_nonneg_left z (weight_nonneg (m := m) (n := n) P i j)]

theorem Frame.upper_piece (e : Frame β k j u H P) (p : 0 ≤ β)
    (h : 0 ≤ q) (b : q ≤ 1) (z : 0 ≤ ε) (m n s r : ℕ) :
    poly β k j u m (n+r*s) s 1 2 - poly β k j u m (n+r*s) s 0 3 -
      q*(poly β k j u m (n+r*s) s 2 1 - poly β k j u m (n+r*s) s 1 2) ≤
    ε + sector H P d (m+r*s) n s (q+ε) (1-ε) := by
  have a : poly β k j u m (n+r*s) s 2 1 ≤ 1 := approx_le p k j u _ _
  refine le_trans ?_ (add_le_add_left (mul_le_of_le_one_right z a) _)
  rw [e.shift _ _ _ _ 2 1 rfl,e.shift _ _ _ _ 0 3 rfl,e.shift _ _ _ _ 1 2 rfl,
    sector,shift_left,← sub_div,← sub_div,← mul_div_assoc,← sub_div,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (e.pos p _ _ _).le
  simp only [total,mixPower,pow_zero,pow_one,one_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have t := tail_upper (power_nn (s := s) i) (power_nn (s := s) j) h b z r
  rw [pow_succ _ r] at t
  linarith only [mul_le_mul_of_nonneg_left t (weight_nonneg (m := m) (n := n) P i j)]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
