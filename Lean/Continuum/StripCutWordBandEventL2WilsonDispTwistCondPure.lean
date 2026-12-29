import StripCutWordBandEventL2WilsonDispTwistLift
import StripCutWordBandEventL2WilsonDispTwistThin
import StripCutWordBandEventL2WilsonDispTwistFixed
/-! The comparison law is the normalized Wilson weight on the full periodic field. -/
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

def norm0 (N : Shape) (β : ℝ) := ∫ U, Torus.gauge β U ∂prior N

lemma norm_pos (N : Shape) (β : ℝ) : 0 < norm0 N β := z_pos N β

def weight (β : ℝ) (U : Field N) := Torus.gauge β U / norm0 N β

lemma weight_pos (β : ℝ) (U : Field N) : 0 < weight β U :=
  div_pos (gauge_pos β U) (norm_pos N β)

lemma weight_cont (N : Shape) (β : ℝ) : Continuous (weight (N:=N) β) :=
  (gauge_continuous β).div_const _

def pureLaw (N : Shape) (β : ℝ) :=
  (prior N).withDensity fun U => ENNReal.ofReal (weight β U)

lemma pure_integral (β : ℝ) {S : Set (Field N)} (h : MeasurableSet S)
    (f : Field N → ℝ) :
    (∫ U in S, f U ∂pureLaw N β) = ∫ U in S, weight β U * f U ∂prior N := by
  have b : Measurable (fun U : Field N => ENNReal.ofReal (weight β U)) :=
    (weight_cont N β).measurable.ennreal_ofReal
  rw [pureLaw,setIntegral_withDensity_eq_setIntegral_toReal_smul b
    (.of_forall fun _ => ENNReal.ofReal_lt_top) f h]
  simp only [ENNReal.toReal_ofReal (weight_pos _ _).le,smul_eq_mul]

instance prob (N : Shape) (β : ℝ) : IsProbabilityMeasure (pureLaw N β) := by
  haveI : IsFiniteMeasure (pureLaw N β) := isFiniteMeasure_withDensity_ofReal
    ((weight_cont N β).integrable_of_hasCompactSupport (μ:=prior N) (.of_compactSpace _)).2
  refine ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩
  change (pureLaw N β).real Set.univ = 1
  have h := pure_integral β (N:=N) MeasurableSet.univ (fun _ => 1)
  simp only [setIntegral_univ,integral_const,smul_eq_mul,mul_one,weight,integral_div] at h
  rw [Measure.restrict_univ] at h
  exact h.trans (div_self (norm_pos N β).ne')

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
