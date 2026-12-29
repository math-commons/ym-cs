import CellGraph
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
variable {I J G : Type} [Fintype I] [Fintype J]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν]

lemma cont [FirstCountableTopology X] [LocallyCompactSpace X] {F : X → G → ℂ}
    (c : Continuous F.uncurry) : Continuous (fun x => ∫ g, F x g ∂ν) := by
  have h := continuous_parametric_integral_of_continuous (μ := ν) c
    (isCompact_univ (X := G))
  rwa [Measure.restrict_univ] at h

lemma gram_integral {u v : I → G → ℂ} (h : ∀ i, Continuous (u i)) (p : ∀ i, Continuous (v i)) :
    (∑ i, conj (∫ g, u i g ∂ν) * (∫ g, v i g ∂ν)) =
      ∫ a, ∫ b, ∑ i, conj (u i a) * v i b ∂ν ∂ν := by
  have w (a : G) :
      (∫ b, ∑ i, conj (u i a) * v i b ∂ν) =
      ∑ i, conj (u i a) * (∫ b, v i b ∂ν) := by
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    exact fun i _ => (continuous_const.mul (p i)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp_rw [w]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const,integral_conj]
  exact fun i _ => ((h i).star.mul continuous_const).integrable_of_hasCompactSupport
    (.of_compactSpace _)

variable [Group G] [MeasurableMul G] [ν.IsMulLeftInvariant]

omit [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G] in
lemma orbit (F : G → G → ℂ) (f : G → ℂ) (h : ∀ a b, F a (a*b) = f b) :
    (∫ a, ∫ b, F a b ∂ν ∂ν) = ∫ b, f b ∂ν := by
  have d (a : G) : (∫ b, F a b ∂ν) = ∫ b, f b ∂ν := by
    rw [← integral_mul_left_eq_self (F a) a]
    simp_rw [h a]
  simp_rw [d]
  simp
end Bridge

end
end YMCS.Torus
