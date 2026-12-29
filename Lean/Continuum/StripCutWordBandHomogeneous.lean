import StripCutWordBandResponse
/-! Homogeneous one-step inequality at fixed circumference. Zero eigenvalues are allowed. -/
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

def oneEdge (s t : ℕ) (a b : ℝ) := a^(4*s-1-t)*b^t

lemma edge_ratio {t : ℕ} (p : 0 < a) (h : t ≤ 4*s-1) (b : ℝ) :
    oneEdge s t a b = a^(4*s-1)*(b/a)^t := by
  rw [oneEdge,div_pow,← mul_div_assoc,eq_div_iff (pow_pos p t).ne',mul_right_comm,
    ← pow_add,Nat.sub_add_cancel h]

lemma response_point (p : 0 ≤ a) (y : 0 ≤ b) (e : 0 ≤ δ) (c : 0 < K)
    (h : 2*K ≤ (s:ℝ)) (r : 0 < s) :
    response s δ K (oneEdge s 0 a b) (oneEdge s 1 a b) (oneEdge s 2 a b) ≤
    exp (8*K) * (oneEdge s (2*s-1) a b + oneEdge s (4*s-1) a b -
      2*oneEdge s (3*s-1) a b) := by
  rcases p.eq_or_lt with j|z
  · have v : 4*s-1-(2*s-1) ≠ 0 := by omega
    have w : 4*s-1-(3*s-1) ≠ 0 := by omega
    simp [← j,oneEdge,response,v,w,show 4*s-1 ≠ 0 by omega,
      show 4*s-1-1 ≠ 0 by omega,show 4*s-1-2 ≠ 0 by omega]
    positivity
  simp only [edge_ratio z (t:=0) (s:=s) (by omega),edge_ratio z (t:=1) (s:=s) (by omega),
    edge_ratio z (t:=2) (s:=s) (by omega),edge_ratio z (t:=2*s-1) (s:=s) (by omega),
    edge_ratio z (t:=3*s-1) (s:=s) (by omega),edge_ratio z (t:=4*s-1) (s:=s) le_rfl,
    pow_zero,pow_one]
  rw [response_scale]
  refine (mul_le_mul_of_nonneg_left (response_ratio (div_nonneg y p) e c h r)
    (pow_nonneg p _)).trans_eq ?_
  rw [show 4*s-1 = 2*s-1+s+s by omega,show 3*s-1 = 2*s-1+s by omega]
  simp only [pow_add]
  ring

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
