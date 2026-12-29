import StripCutWordBandEventL2WilsonDispTwistFisherGround
/-! Sharp-order small-angle bound for Wilson at all dyadic strip lengths. -/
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
namespace Fisher
open Conditional Block
variable {k : ℤ}

variable {p : ℕ → Site N × Axis} {a : Axis} {V : SU}
variable {F H : Field N → ℝ} {L : Field N → SU} {μ : Measure SU}
variable {T S : Field N → Field N} {u : ℝ}

lemma raw_bound (s : Straight p d a) (g : 0 ≤ β) (V : SU) :
    cost (Conditional.weight β) (bend p (V^2) d) ≤ 2*Block.priceAt β d V := by
  have h := wilson_ok N β
  have b := preserve_bend s.simple (V^2)
  have t := preserve_bend s.simple V⁻¹
  have f (W : SU) : Integrable (fun U => Conditional.weight β (bend p W d U)) (prior N) :=
    (h.comp (preserve_bend s.simple W)).finite
  have i : Integrable (fun U => Conditional.weight β (bend p V d U) +
      Conditional.weight β (bend p V⁻¹ d U)) (prior N) := (f V).add (f V⁻¹)
  have z : Integrable (fun U => shift (Conditional.weight β) (bend p (V^2) d)
      (bend p V⁻¹ d U)) (prior N) := t.integrable_comp_of_integrable (shift_int h b)
  have l := integral_mono z (i.sub (h.finite.const_mul (2*exp (-Block.priceAt β d V))))
    (mid_upper s g V)
  simp only [Pi.sub_apply] at l
  rw [change t (shift_meas h b),integral_sub i (h.finite.const_mul _),
    integral_add (f V) (f V⁻¹),change (preserve_bend s.simple V) h.meas,
    change t h.meas,integral_const_mul,h.total] at l
  unfold cost
  linarith only [l,Real.add_one_le_exp (-Block.priceAt β d V)]

theorem wilson_bound (s : Straight p d a) (g : 0 ≤ β) (v : V ∈ nearId) :
    cost (Conditional.weight β) (bend p V d) ≤ 6*β*d*(1-halfTrace V) := by
  obtain ⟨W,e,q,b⟩ := halve v
  have u : 2*(1-halfTrace W) ≤ 1-halfTrace V := by
    linarith only [b,mul_nonneg q.le (sub_nonneg.mpr ((le_abs_self _).trans (half_bounds W)))]
  have f := raw_bound s g W
  rw [e,Block.priceAt] at f
  linarith only [f,mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ 6*β*d by positivity)]

end Fisher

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
