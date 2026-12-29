import StripCutWordBandGeometric
/-! A universal second-moment estimate at separation two, with no regularity hypothesis on the masks. -/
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

lemma square_point (p : 0 ≤ a) (y : 0 ≤ b) (r : 0 < s) :
    (s:ℝ)^2*(oneEdge s (2*s-2) a b + oneEdge s (2*s) a b - 2*oneEdge s (2*s-1) a b) ≤
    oneEdge s (s-1) a b + oneEdge s (3*s-1) a b - 2*oneEdge s (2*s-1) a b := by
  rcases p.eq_or_lt with j|z
  · simp [← j,oneEdge,show 4*s-1-(s-1) ≠ 0 by omega,show 4*s-1-2*s ≠ 0 by omega,
      show 4*s-1-(2*s-1) ≠ 0 by omega,show 4*s-1-(3*s-1) ≠ 0 by omega,
      show 4*s-1-(2*s-2) ≠ 0 by omega]
  simp only [edge_ratio z (t:=s-1) (s:=s) (by omega),edge_ratio z (t:=2*s) (s:=s) (by omega),
    edge_ratio z (t:=2*s-1) (s:=s) (by omega),edge_ratio z (t:=3*s-1) (s:=s) (by omega),
    edge_ratio z (t:=2*s-2) (s:=s) (by omega)]
  rw [show 3*s-1=s-1+s+s by omega,show 2*s-1=s-1+s by omega,
    show 2*s-2=s-1+(s-1) by omega,
    show (b/a)^(2*s) = (b/a)^(s-1+s)*(b/a) by rw [← pow_succ]; congr 1; omega]
  simp only [pow_add]
  have h := mul_le_mul_of_nonneg_left (square_ratio (div_nonneg y p) s)
    (show 0 ≤ a^(4*s-1)*(b/a)^(s-1) by positivity)
  have v : (b/a)^s = (b/a)^(s-1)*(b/a) := by rw [← pow_succ,Nat.sub_add_cancel r]
  rw [v] at h ⊢
  linarith only [h]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
