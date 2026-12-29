import CutWilson
/-!
# An integrated finite Gram expansion with fixed boundary variables
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

variable {Y I : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Fintype I] {μ : Measure Y} [IsFiniteMeasure μ]

def feature (μ : Measure Y) (p : Y → ℂ) (f : Y → ℝ) :=
  ∫ x, p x * (f x : ℂ) ∂μ

lemma average_features (μ : Measure Y) [IsFiniteMeasure μ] (p : I → Y → ℂ)
    (c : ∀ i, Continuous (p i)) {f g : Y → ℝ} (h : Continuous f) (v : Continuous g) :
    (∫ u, ∫ w, (∑ i, conj (p i w) * p i u) * ((f u : ℂ) * (g w : ℂ)) ∂μ ∂μ)
      = ∑ i, feature μ (p i) f * conj (feature μ (p i) g) := by
  let a := fun i u => p i u * (f u : ℂ)
  let b := fun i w => conj (p i w * (g w : ℂ))
  have ca (i) : Continuous (a i) := (c i).mul (Complex.continuous_ofReal.comp h)
  have cb (i) : Continuous (b i) :=
    Complex.continuous_conj.comp ((c i).mul (Complex.continuous_ofReal.comp v))
  have t (u w : Y) : (∑ i, conj (p i w) * p i u) * ((f u : ℂ) * (g w : ℂ)) =
      ∑ i, a i u * b i w := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [a,b,map_mul,Complex.conj_ofReal]
    ring
  have r (u : Y) : (∫ w, ∑ i, a i u * b i w ∂μ) =
      ∑ i, a i u * ∫ w, b i w ∂μ := by
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun i _ => ((cb i).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  simp_rw [t,r]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_mul_const]
    unfold feature a b
    rw [integral_conj]
  · exact fun i _ => ((ca i).integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _

end SiteCut

#print axioms SiteCut.average_features

end FiveBox
end YMCS.Marked.FiniteLevel
