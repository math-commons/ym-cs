import StripCutWordBandEventL2WilsonDispTwistFisherProduct
/-! An angular upper estimate using only the positive representative and its midpoint loss. -/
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

lemma mid_tilted (h : Model β F L μ) (s : Straight p d a) (g : 0 ≤ β) (V : SU) (U : Field N) :
    shift (liftWeight β F) (bend p (V^2) d) (bend p V⁻¹ d U) ≤
      (liftWeight β F (bend p V d U) + liftWeight β F (bend p V⁻¹ d U) -
        (2*(1-Block.priceAt β d V))*liftWeight β F U) +
      2*(Conditional.weight β U*curvature F p d V U) := by
  have w := congrFun (opposite s.simple V) U
  rw [comp_apply] at w
  rw [shift,w]
  linarith only [Real.sq_sqrt (h.ok.nn (bend p V d U)),
    Real.sq_sqrt (h.ok.nn (bend p V⁻¹ d U)),product h s g V U]

theorem upper (h : Model β F L μ) (s : Straight p d a) (g : 0 ≤ β) (V : SU) :
    cost (liftWeight β F) (bend p (V^2) d) ≤
      2*Block.priceAt β d V + 2*deficitAt β F p d V := by
  have b := preserve_bend s.simple (V^2)
  have t := preserve_bend s.simple V⁻¹
  have f (W : SU) : Integrable (fun U => liftWeight β F (bend p W d U)) (prior N) :=
    (h.ok.comp (preserve_bend s.simple W)).finite
  have i : Integrable (fun U => liftWeight β F (bend p V d U) +
      liftWeight β F (bend p V⁻¹ d U)) (prior N) := (f V).add (f V⁻¹)
  have m : Integrable (fun U => liftWeight β F (bend p V d U) +
      liftWeight β F (bend p V⁻¹ d U) - (2*(1-Block.priceAt β d V))*liftWeight β F U) (prior N) :=
    i.sub (h.ok.finite.const_mul _)
  have z : Integrable (fun U => shift (liftWeight β F) (bend p (V^2) d)
      (bend p V⁻¹ d U)) (prior N) := t.integrable_comp_of_integrable (shift_int h.ok b)
  have l := integral_mono z (m.add ((finite_curvature h p d V).const_mul 2)) (mid_tilted h s g V)
  simp only [Pi.add_apply] at l
  rw [change t (shift_meas h.ok b),integral_add m ((finite_curvature h p d V).const_mul 2),
    integral_sub i (h.ok.finite.const_mul _),integral_add (f V) (f V⁻¹),
    change (preserve_bend s.simple V) h.ok.meas,change t h.ok.meas,
    integral_const_mul,h.ok.total,integral_const_mul] at l
  have y := pure_integral β MeasurableSet.univ (curvature F p d V)
  simp only [setIntegral_univ] at y
  unfold cost deficitAt
  rw [y]
  linarith only [l]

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
