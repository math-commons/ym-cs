import LevelBendFubini
/-!
# One-coordinate substitution inside a product of compact sets
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Bend
open YMCS.Contour
variable {ι E : Type} {i : ι} {K : Set E}
def box (ι : Type) (K : Set E) := Set.univ.pi (fun _ : ι => K)

lemma in_box {x : ι → E} : x ∈ box ι K ↔ ∀ i, x i ∈ K := by
  simp [box,Set.mem_pi]

variable [DecidableEq ι]

lemma update {x : ι → E} {y : E} (h : ∀ j, j ≠ i → x j ∈ K) :
    Function.update x i y ∈ box ι K ↔ y ∈ K := by
  rw [in_box]
  constructor
  · exact fun a => by simpa using a i
  intro hy j
  by_cases p : j = i
  · simpa [p] using hy
  rw [Function.update_of_ne p]
  exact h _ p

variable [MeasurableSpace E] {μ : Measure E}
lemma slice (m : MeasurableSet K) (f : (ι → E) → ℂ) {x : ι → E}
    (h : ∀ j, j ≠ i → x j ∈ K) :
    (∫ y, (box ι K).indicator f (Function.update x i y) ∂μ) =
      ∫ y in K, f (Function.update x i y) ∂μ := by
  rw [← integral_indicator m]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [Set.indicator,update h])

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
  [FiniteDimensional ℝ E] {f g : (ι → E) → ℂ}
theorem step [μ.IsAddHaarMeasure] (compact : IsCompact K) (i : ι)
    (hf : ContinuousOn f (box ι K)) (hg : ContinuousOn g (box ι K))
    (eq : ∀ x, (∀ j, j ≠ i → x j ∈ K) →
      ∫ y in K, f (Function.update x i y) ∂μ = ∫ y in K, g (Function.update x i y) ∂μ) :
    ∫ x in box ι K, f x ∂Measure.pi (fun _ => μ) =
      ∫ x in box ι K, g x ∂Measure.pi (fun _ => μ) := by
  have c : IsCompact (box ι K) := isCompact_univ_pi fun _ => compact
  have a := c.measurableSet
  rw [← integral_indicator a,← integral_indicator a]
  refine one_coordinate i ((integrable_indicator_iff a).2 (hf.integrableOn_compact c))
    ((integrable_indicator_iff a).2 (hg.integrableOn_compact c)) ?_
  intro x
  by_cases h : ∀ j, j ≠ i → x j ∈ K
  · rw [slice compact.measurableSet f h,slice compact.measurableSet g h]
    exact eq _ h
  push Not at h
  obtain ⟨j,hj,j₀⟩ := h
  have off (y : E) : Function.update x i y ∉ box ι K := by
    intro m
    exact j₀ (by simpa [Function.update_of_ne hj] using (in_box.mp m j))
  simp only [Set.indicator_of_notMem (off _)]

#print axioms step

end Bend

end YMCS.Level.PureGuard
