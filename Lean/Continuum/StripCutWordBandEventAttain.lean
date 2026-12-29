import StripCutWordBandEventJordan
/-! A measurable set and its complement attain both endpoints. No approximate maximizer is needed. -/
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

lemma endpoints (ν : SignedMeasure X) :
    ∃ S : Set X, MeasurableSet S ∧ ν S = plus ν ∧ ν Sᶜ = -(minus ν) := by
  obtain ⟨S,h,a,b⟩ := ν.toJordanDecomposition.mutuallySingular
  have y : ν.toJordanDecomposition.posPart.real S = 0 := by simp [measureReal_def,a]
  have z : ν.toJordanDecomposition.negPart.real Sᶜ = 0 := by simp [measureReal_def,b]
  refine ⟨Sᶜ,h.compl,?_,?_⟩
  · rw [parts h.compl,z,sub_zero,measureReal_compl h,y,sub_zero]
    rfl
  rw [compl_compl,parts h,y,zero_sub]
  rw [measureReal_compl h] at z
  exact congrArg Neg.neg (sub_eq_zero.mp z).symm

theorem optimum (ν : SignedMeasure X) :
    ∃ S : Set X, MeasurableSet S ∧ |ν S| = peak ν := by
  obtain ⟨S,h,p,q⟩ := endpoints ν
  rcases le_total (minus ν) (plus ν) with e|e
  · exact ⟨S,h,by rw [p,peak,max_eq_left e,abs_of_nonneg (show 0 ≤ plus ν from measureReal_nonneg)]⟩
  exact ⟨Sᶜ,h.compl,by rw [q,abs_neg,peak,max_eq_right e,
    abs_of_nonneg (show 0 ≤ minus ν from measureReal_nonneg)]⟩

theorem positive_optimum (e : ν Set.univ = 0) :
    ∃ S : Set X, MeasurableSet S ∧ ν S = tv ν / 2 := by
  obtain ⟨S,h,p,_⟩ := endpoints ν
  exact ⟨S,h,by rw [p,← half e,peak,balanced e,max_self]⟩

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
