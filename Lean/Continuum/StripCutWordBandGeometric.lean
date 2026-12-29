import StripCutWordBandMiddle
/-! The long-step curvature controls the central one-step square with the full squared time conversion factor. -/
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

lemma reflected_am {q : ℝ} (p : 0 ≤ q) (s : ℕ) :
    s * (Real.sqrt q)^(s-1) ≤ ∑ i ∈ range s, q^i := by
  have a : ∑ _i ∈ range s, 2*(Real.sqrt q)^(s-1) ≤
      ∑ i ∈ range s, (q^i + q^(s-1-i)) := by
    apply sum_le_sum
    intro i h
    have z : i ≤ s-1 := by have := mem_range.mp h; omega
    have b (j : ℕ) : ((Real.sqrt q)^j)^2 = q^j := by
      rw [← pow_mul,mul_comm j,pow_mul,Real.sq_sqrt p]
    rw [show (Real.sqrt q)^(s-1) = (Real.sqrt q)^i*(Real.sqrt q)^(s-1-i) by
      rw [← pow_add,Nat.add_sub_of_le z]]
    nlinarith only [sq_nonneg ((Real.sqrt q)^i-(Real.sqrt q)^(s-1-i)),b i,b (s-1-i)]
  rw [sum_add_distrib,sum_range_reflect (fun i => q^i) s,sum_const,card_range,nsmul_eq_mul] at a
  linarith only [a]

lemma square_ratio {q : ℝ} (p : 0 ≤ q) (s : ℕ) :
    (s:ℝ)^2*q^(s-1)*(1-q)^2 ≤ (1-q^s)^2 := by
  have h := pow_le_pow_left₀ (by positivity) (reflected_am p s) 2
  rw [mul_pow,← pow_mul,mul_comm (s-1),pow_mul,Real.sq_sqrt p] at h
  rw [← geom_sum_mul_neg q s,mul_pow]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
