import StripCutWordBandEventL2Homogeneous
/-! An exact comparison of the damped commutator at two time scales on any positive finite transfer frame. -/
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
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}

variable (H : Panel) (P : WilsonSlice.Mat H.J)

def squareAt (m n s : ℕ) :=
  (reflected H P (m+2*s) n).re + (reflected H P m (n+2*s)).re -
    2*(reflected H P (m+s) (n+s)).re

lemma expand_square (m n s : ℕ) :
    squareAt H P m n s = ∑ i, ∑ j,
      ((basis H).e i ^ m * (basis H).e j ^ n * ‖Cutoff.rotate H P j i‖^2) *
        ((basis H).e i ^ s - (basis H).e j ^ s)^2 := by
  simp only [squareAt,expand_trace,Complex.ofReal_re,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [pow_add,pow_mul]
  ring

theorem wide (m n k : ℕ) :
    ((k:ℝ)+1)^2*squareAt H P (m+k) (n+k) 1 ≤ squareAt H P m n (k+1) := by
  rw [expand_square,expand_square]
  simp only [mul_sum,pow_one]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have a := (basis H).nn i
  have b := (basis H).nn j
  have e := mul_le_mul_of_nonneg_left (homogeneous a b k)
    (mul_nonneg (mul_nonneg (pow_nonneg a m) (pow_nonneg b n)) (sq_nonneg ‖Cutoff.rotate H P j i‖))
  simp only [pow_add,mul_pow] at e ⊢
  exact le_trans (le_of_eq (by ring)) e

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
