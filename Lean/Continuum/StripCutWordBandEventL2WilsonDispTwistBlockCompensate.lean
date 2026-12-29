import StripCutWordBandEventL2WilsonDispTwistBlockExcess
/-! An exact compensated integral. It retains the sign of the determinant and the gauge surplus. -/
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
variable {L : Field N → SU} {p : ℕ → Site N × Axis} {a : Axis}
variable {A B : ℕ} {q : SliceSpace A B → SU} {V : SU}

def defect (β : ℝ) (k : ℤ) (p : ℕ → Site N × Axis) (d : ℕ)
    (L : Field N → SU) (n : ℕ) (V : SU) :=
  ∫ U, profile n (L U) * remaining β k p d V U ∂prior N

lemma split_int (β : ℝ) (k : ℤ) (p : ℕ → Site N × Axis) (d : ℕ)
    (c : Continuous L) (n : ℕ) (V : SU) :
    variation β k p d L n V =
      2*(1-exp (-priceAt β d V))*readProfile β k L n 1 + defect β k p d L n V := by
  have y : Continuous (delta β k p d V) := ((rho_cont N β k).const_mul 2).sub
    (((rho_cont N β k).comp (bend_cont p V d)).add ((rho_cont N β k).comp (bend_cont p V⁻¹ d)))
  let b := 2*(1-exp (-priceAt β d V))
  have t : Continuous (remaining β k p d V) := by
    have e : remaining β k p d V = fun U => delta β k p d V U - b*rho β k U := by
      funext U
      rw [split_delta,add_sub_cancel_left]
    rw [e]
    exact y.sub ((rho_cont _ _ _).const_mul b)
  have z : Integrable (fun U => profile n (L U) * remaining β k p d V U) (prior N) :=
    (((profile_cont n).comp c).mul t).integrable_of_hasCompactSupport (.of_compactSpace _)
  have q : Integrable (fun U => profile n (L U) * rho β k U) (prior N) :=
    (((profile_cont n).comp c).mul (rho_cont _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [variation,split_delta,mul_add,mul_left_comm (profile n _) (2*(1-exp _)),readProfile,
    one_mul,defect]
  rw [integral_add (q.const_mul b) z,integral_const_mul]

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
