import StripCutWordBandEventWeighted
import StripCutWordBandEventDifference
/-! The real marked functional comes from the signed regulator. Changing the sign of the level conjugates the expectation and leaves the real part unchanged. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

def realWeight (β : ℝ) (k : ℤ) (f : Mask (Field N)) (U : Field N) :=
  f.f U * (fullLaw β k U).re

lemma weight_int (β : ℝ) (k : ℤ) (f : Mask (Field N)) :
    Integrable (realWeight β k f) (prior N) := by
  exact f.int (Complex.continuous_re.comp (full_cont β k))

lemma real_expected (p : 0 ≤ β) (k : ℤ) (f : Mask (Field N)) :
    (expected β k f).re = ∫ U, realWeight β k f U ∂prior N := by
  have e := integral_re (f.int (μ:=prior N) (full_cont β k))
  rw [expected_sign p k f]
  split <;> try rw [Complex.conj_re]
  all_goals
    refine e.symm.trans ?_
    exact integral_congr_ae (.of_forall fun U => by simp [realWeight,Complex.real_smul])

theorem real_functional (p : 0 ≤ β) (k : ℤ) (F : Mask X → Mask (Field N))
    (proj : Field N → X) (h : Measurable proj)
    (q : ∀ f U, (F f).f U = f.f (proj U) * (F .empty).f U) :
    Represents (fun f => (expected β k (F f)).re)
      (pushed (prior N) proj (realWeight β k (F .empty))) := by
  apply (push_represents h (weight_int β k (F .empty))).congr
  intro f
  rw [real_expected p,against]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [realWeight,q f,mul_assoc]

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
