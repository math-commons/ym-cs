import StripCutWordBandEventL2WilsonDispTwistBlockSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-! Convex cost of a density and a tangent inequality on a rare event. -/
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
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Block
variable {k : ℤ}

open Conditional
variable {μ ν : Measure X} {S : Set X} {f : X → ℝ} {u r s : ℝ} {M : ℕ}

def phi (x : ℝ) := x * Real.log x - x + 1

lemma phi_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ phi x := by
  unfold phi
  linarith only [Real.self_sub_one_le_mul_log h]

lemma phi_upper {x : ℝ} (h : 0 ≤ x) : phi x ≤ x^2+1 := by
  rcases h.eq_or_lt with t|t
  · simp [← t,phi]
  unfold phi
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos t) h,h]

lemma tangent {x : ℝ} (h : 0 ≤ x) (r : ℝ) : r*x - exp r ≤ phi x := by
  rcases h.eq_or_lt with t|t
  · rw [← t]
    simp only [phi,mul_zero,zero_mul,sub_zero,zero_add]
    linarith only [Real.exp_pos r]
  have e := Real.add_one_le_exp (r - Real.log x)
  rw [Real.exp_sub,Real.exp_log t] at e
  unfold phi
  linarith only [(le_div_iff₀ t).mp e]

lemma phi_int [IsFiniteMeasure μ] (d : Conditional.Comparison μ ν f) :
    Integrable (fun x => phi (f x)) μ := by
  have m : Measurable (fun x => phi (f x)) :=
    ((d.meas.mul d.meas.log).sub d.meas).add measurable_const
  apply (d.mem.integrable_sq.add (integrable_const (1:ℝ))).mono' m.aestronglyMeasurable
  filter_upwards [d.nn] with x l
  rw [Real.norm_eq_abs,abs_of_nonneg (phi_nonneg l)]
  exact phi_upper l

end Block

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
