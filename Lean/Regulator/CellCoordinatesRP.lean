import CellRP
import CellGapGram
import CellRotate
import TorusObservables
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
open WilsonFree
variable {N M : Shape}

open Vacuum.Forest.Coupling Vacuum.Comparison Bridge.Chart
variable {β : ℝ} {K : ℤ} {j : ℕ}

open scoped ComplexOrder
open Bridge.Plane

lemma pull_integral (v : Site N) (p : Order) (β : ℝ) (k t : ℤ)
    (w : ∀ U, density β t (reindex v p U) = density β k U)
    {f : Field (N ∘ p) → ℂ} (m : Measurable f) :
    (∫ U, density β t U * f U ∂prior (N ∘ p)) =
      ∫ U, density β k U * f (reindex v p U) ∂prior N := by
  have g := measure_reindex v p
  rw [← g.map_eq,integral_map g.measurable.aemeasurable]
  · simp only [w]
  exact ((density_continuous β t).measurable.mul m).aestronglyMeasurable

lemma divide {z : ℂ} (w : 0 ≤ z) (N : Shape) (h : 0 ≤ β) (k : ℤ) :
    0 ≤ z / Z N β k := by
  obtain ⟨u,v⟩ := strict_trace N h k
  obtain ⟨a,d⟩ := Complex.nonneg_iff.mp w
  have e : z = ↑z.re := Complex.ext rfl d.symm
  rw [e,u,← Complex.ofReal_div]
  exact Complex.zero_le_real.mpr (div_nonneg a v.le)

theorem reflect (v : Site N) (p : Order) {r : ℕ} (d : Across (N ∘ p) r)
    (h : 0 ≤ β) (k : ℤ) {f : Interior (N ∘ p) r → ℂ} {c : ℝ} (m : Measurable f)
    (q : ∀ x, ‖f x‖ ≤ c) :
    0 ≤ expectation β k (fun U => f (d.near (reindex v p U)) *
      conj (f (d.far (reindex v p U)))) := by
  obtain ⟨t,w⟩ := density_reindex v p β k
  let g := fun U => f (d.near U) * conj (f (d.far U))
  have u : Measurable g :=
    (m.comp (d.left)).mul (Complex.continuous_conj.measurable.comp (m.comp (d.right)))
  unfold expectation
  apply divide _ N h
  rw [← pull_integral v p β k t w u]
  simpa only [g,mul_assoc] using d.positive h t m q

/-- Normalized link reflection in any axis at any pair of opposite
cuts. The two crossing layers of links are integrated without insertions. -/
theorem wilson_reflection (v : Site N) (p : Order) {r : ℕ} (e : (N (p 2)).val = r+1+r+1)
    (h : 0 ≤ β) (k : ℤ) {f : Interior (N ∘ p) r → ℂ} {c : ℝ} (m : Measurable f)
    (q : ∀ x, ‖f x‖ ≤ c) :
    0 ≤ expectation β k (fun U => f (early e (reindex v p U)) *
      conj (f (late e (reindex v p U)))) :=
  reflect v p (cuts e) h k m q

/-- Site reflection across two opposite spatial slices. With a period
of 2(r+2), the test uses spatial links on r+1 consecutive slices and
all bonds internal to them. Both boundary slices are integrated freely. -/
theorem site_reflection (v : Site N) (p : Order) {r : ℕ}
    (e : (N (p 2)).val = 2*(r+2)) (h : 0 ≤ β) (k : ℤ)
    {f : Interior (N ∘ p) r → ℂ} {c : ℝ} (m : Measurable f) (q : ∀ x, ‖f x‖ ≤ c) :
    let d := withGaps (N := N ∘ p) (r := r) (s := 0)
      (show (N (p 2)).val = Bridge.Plane.gap r 0 by unfold Bridge.Plane.gap panelWidth; omega)
    0 ≤ expectation β k (fun U => f (d.near (reindex v p U)) *
      conj (f (d.far (reindex v p U)))) :=
  reflect v p _ h k m q

end Rigid

end
end YMCS.Torus
