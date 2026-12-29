import StripCutWordBandEventSingle
/-! A reflected square of a Hermitian insertion is largest at an endpoint of a fixed-length time circle. -/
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
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}

open Matrix
variable {P : WilsonSlice.Mat H.J}

lemma rearrange (p : 0 ≤ a) (q : 0 ≤ b) (m n : ℕ) :
    a^m*b^n + b^m*a^n ≤ a^(m+n)+b^(m+n) := by
  rw [pow_add,pow_add]
  rcases le_total a b with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ p h m))
      (sub_nonneg.mpr (pow_le_pow_left₀ p h n))]
  linarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ q h m))
    (sub_nonneg.mpr (pow_le_pow_left₀ q h n))]

lemma corner (h : P.IsHermitian) (m n : ℕ) :
    (reflected H P m n).re ≤ (H.T^(m+n) * P * P).trace.re := by
  let Q := Cutoff.rotate H P
  have e : Qᴴ = Q := by simp only [Q,Cutoff.rotate,conjTranspose_mul,
    conjTranspose_conjTranspose,h.eq,Matrix.mul_assoc]
  have y (i j : H.J) : ‖Q i j‖ = ‖Q j i‖ := by
    have u := congrArg (fun B : WilsonSlice.Mat H.J => ‖B j i‖) e
    simpa only [conjTranspose_apply,norm_star] using u
  rw [show (H.T^(m+n) * P * P).trace = reflected H P (m+n) 0 by
    rw [reflected,pow_zero,h.eq,Matrix.mul_one]]
  rw [expand_trace,expand_trace,Complex.ofReal_re,Complex.ofReal_re]
  let F := fun (a b : ℕ) (i j : H.J) =>
    (basis H).e i ^ a * (basis H).e j ^ b * ‖Q j i‖^2
  have v (a b : ℕ) :
      2*(∑ i, ∑ j, F a b i j) = ∑ i, ∑ j, (F a b i j+F a b j i) := by
    rw [two_mul]
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun i j => F a b j i)]
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ)<2)
  change 2*(∑ i, ∑ j, F m n i j) ≤ 2*(∑ i, ∑ j, F (m+n) 0 i j)
  rw [v,v]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [F,pow_zero,mul_one,y i j]
  linarith only [mul_le_mul_of_nonneg_right (rearrange ((basis H).nn i) ((basis H).nn j)
    m n) (sq_nonneg ‖Q j i‖)]

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
