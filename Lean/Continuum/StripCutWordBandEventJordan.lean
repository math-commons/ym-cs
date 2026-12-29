import StripCutWordBandEnvelope
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
/-! Exact event optimizer for a finite real signed measure, including its normalization when the total mass is zero. -/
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

def plus (ν : SignedMeasure X) := ν.toJordanDecomposition.posPart.real Set.univ
def minus (ν : SignedMeasure X) := ν.toJordanDecomposition.negPart.real Set.univ
def peak (ν : SignedMeasure X) := max (plus ν) (minus ν)
def tv (ν : SignedMeasure X) := ν.totalVariation.real Set.univ

lemma parts {S : Set X} (h : MeasurableSet S) :
    ν S = ν.toJordanDecomposition.posPart.real S - ν.toJordanDecomposition.negPart.real S := by
  conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
  exact Measure.toSignedMeasure_sub_apply h

lemma bound {S : Set X} (h : MeasurableSet S) :
    -(minus ν) ≤ ν S ∧ ν S ≤ plus ν := by
  rw [parts h]
  constructor
  · have b : ν.toJordanDecomposition.negPart.real S ≤ minus ν :=
      measureReal_mono (Set.subset_univ S)
    linarith only [b,measureReal_nonneg (μ:=ν.toJordanDecomposition.posPart) (s:=S)]
  exact (sub_le_self _ measureReal_nonneg).trans (measureReal_mono (Set.subset_univ S))

lemma abs_bound {S : Set X} (h : MeasurableSet S) : |ν S| ≤ peak ν :=
  abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans (bound h).1,
    (bound h).2.trans (le_max_left _ _)⟩

lemma tv_eq : tv ν = plus ν + minus ν := by
  rw [tv,totalVariation,measureReal_add_apply]
  rfl

lemma balanced (e : ν Set.univ = 0) : plus ν = minus ν :=
  sub_eq_zero.mp ((parts MeasurableSet.univ).symm.trans e)

lemma half (e : ν Set.univ = 0) : peak ν = tv ν / 2 := by
  rw [peak,tv_eq,balanced e,max_self]
  ring

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
