import StripCutWordBandEventL2WilsonDispTwistCondUnique
/-! Class averaging a version of the density yields a measurable function of the half trace alone. -/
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
namespace Conditional
variable {k : ℤ}

variable {μ ν : Measure SU} {r : SU → ℝ}

def radial (r : SU → ℝ) (z : ℝ) := ∫ g, r (turn g (diagonal z)) ∂Torus.haar

lemma radial_meas (h : Measurable r) : Measurable (radial r) := by
  have t : Continuous (fun z : ℝ × SU => turn z.2 (diagonal z.1)) := by
    unfold turn
    exact ((continuous_snd.mul (diagonal_cont.comp continuous_fst)).mul continuous_snd.inv)
  exact ((h.comp t.measurable).stronglyMeasurable.integral_prod_right' (ν:=Torus.haar)).measurable

lemma radial_read (r : SU → ℝ) (a : SU) :
    radial r (halfTrace a) = ∫ g, r (turn g a) ∂Torus.haar := by
  obtain ⟨u,e⟩ := representative a
  letI := Vacuum.Slice.right_haar
  have t := integral_mul_right_eq_self (μ:=Torus.haar) (fun g => r (turn g a)) u
  unfold radial
  rw [← e]
  exact (integral_congr_ae (.of_forall fun g => congrArg r
    (show turn g (u*a*u⁻¹) = turn (g*u) a by unfold turn; group))).trans t

theorem radial_eq [IsFiniteMeasure μ] (a : Central μ) (b : Central ν)
    (d : Comparison μ ν r) : radial r ∘ halfTrace =ᵐ[μ] r := by
  have m : MeasurableSet {z : SU × SU | r (turn z.1 z.2) = r z.2} :=
    measurableSet_eq_fun (d.meas.comp (by unfold turn; fun_prop)) (d.meas.comp measurable_snd)
  have t : ∀ᵐ x ∂μ, ∀ᵐ g ∂Torus.haar, r (turn g x) = r x :=
    (Measure.ae_ae_comm (p:=fun g x => r (turn g x) = r x) m).mp
      (.of_forall (equivariant a b d))
  filter_upwards [t] with x h
  rw [Function.comp_apply,radial_read,integral_congr_ae h,integral_const,probReal_univ,one_smul]

end Conditional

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
