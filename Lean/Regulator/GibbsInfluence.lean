import GibbsMode
import GibbsOscillation
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}

open Conditioned

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma Bent.mix {f g : E → ℝ} (p : Bent R f) (q : Bent R g)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Bent R (line f (fun x => g x - f x) t) := by
  intro x a y b
  unfold line
  linarith only [mul_le_mul_of_nonneg_left (p x a y b) (sub_nonneg.mpr ht.2.le),
    mul_le_mul_of_nonneg_left (q x a y b) ht.1.le]

/-- The change in a one-triple conditional expectation is controlled by
two Lipschitz costs. No derivative on the boundary is required. -/
theorem influence (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (r : 0 < R) {f g h : E → ℝ}
    (c : Continuous f) (d : Continuous g) (e : Continuous h)
    (p : Bent R f) (q : Bent R g)
    {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (l : ∀ x ∈ closedBall (0:E) R, ∀ y ∈ closedBall (0:E) R,
      |h x-h y| ≤ a*dist x y)
    (j : ∀ x ∈ closedBall (0:E) R, ∀ y ∈ closedBall (0:E) R,
      |(g x-f x)-(g y-f y)| ≤ b*dist x y) :
    |avg (law μ R) g h - avg (law μ R) f h| ≤ 256*a*b := by
  letI := prob μ r
  apply (single μ R).change c d e
  intro t ht
  have k : Continuous (line f (fun x => g x - f x) t) := by unfold line; fun_prop
  obtain ⟨m,hm,bm⟩ := mode μ dim r k (p.mix q ht)
  exact ((single μ R).estimate pa pb k e (d.sub c) (continuous_id.dist
    (continuous_const (y := m))) bm
    (fun x hx => l x hx m hm) (fun x hx => j x hx m hm)).trans_eq (by ring)

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X}
    {f h g : X → ℝ}

lemma Window.compare (w : Window ν S) {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (c : Continuous f) (d : Continuous g) (e : Continuous h)
    {u v : ℝ} (p : ∀ x ∈ S, |h x - u| ≤ a)
    (q : ∀ x ∈ S, |(g x-f x)-v| ≤ b) :
    |avg ν g h - avg ν f h| ≤ 2*a*b := by
  apply w.change c d e
  intro t _
  exact w.bounded pa pb (by unfold line; fun_prop) e (d.sub c) p q

end YMCS.Gibbs
end
