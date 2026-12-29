import StripCutWordBandHomogeneous
/-! Sum the local response over the positive finite transfer weights without dividing by eigenvalues. -/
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

def edgeSum (H : Panel) (P : Mat H.J) (m s t : ℕ) :=
  total H P m 0 1 (oneEdge s t)

theorem sum_response (P : Mat H.J) (m : ℕ) (e : 0 ≤ δ) (c : 0 < K)
    (h : 2*K ≤ (s:ℝ)) (r : 0 < s) :
    response s δ K (edgeSum H P m s 0) (edgeSum H P m s 1) (edgeSum H P m s 2) ≤
    exp (8*K) * (edgeSum H P m s (2*s-1) + edgeSum H P m s (4*s-1) -
      2*edgeSum H P m s (3*s-1)) := by
  simp only [edgeSum,total,response,← sum_sub_distrib,← sum_add_distrib,mul_sum,sum_div]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have z := mul_le_mul_of_nonneg_left (response_point (power_nn (s:=1) i)
    (power_nn (s:=1) j) e c h r) (weight_nonneg (m:=m) (n:=0) P i j)
  rw [← response_scale] at z
  refine z.trans_eq ?_
  ring

lemma edge_trace (P : Mat H.J) (m s t : ℕ) :
    (reflected H P (m+(4*s-1-t)+1) (t+1)).re = edgeSum H P m s t := by
  rw [expand_trace,Complex.ofReal_re,edgeSum,total]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [weight,ratioPower,oneEdge,pow_one,pow_add]
  ring

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
