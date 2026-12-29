import LoopMarkedQuadratic

/-!
# Uniform fourth-order error of complex deleted logarithms with all inherited sources
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

variable (v : α → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1)
variable [LinearOrder ι] [Fintype ι] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    {B : Finset ι} {x : ι} (hx : x ∈ B)


def residual (B : Finset ι) (x : ι) := Complex.log (actual V P μ B v /
  actual V P μ (B.erase x) v) - low V P v μ B x

include dim row hx hv in
theorem high_four (sl : P.t < P.u) :
    HasSum (fun i => if 4 ≤ highOrder V i then power v i * coeff V P μ B x i else 0)
      (residual V P v μ B x) := by
  have a := ((coefficients V P μ dim row sl hx).2.2 v hv).2.2
  refine (a.sub (through_three V P v hv μ dim row hx sl)).congr_fun ?_
  intro i
  by_cases h : 4 ≤ highOrder V i
  · simp [h,not_lt_of_ge h]
  simp [h,lt_of_not_ge h]

open YMCS.Marked.Rows
variable (s : Spare P) (h : Row V (twice P s))
include dim h hx hv in
theorem residual_bound :
    ‖residual V (twice P s) v μ B x‖ ≤ expense P.δ 4 * P.t^4 := by
  let Q := twice P s
  have a := high_four V Q v hv μ dim h hx (still_open P s)
  have z := (coefficients V Q μ dim h (still_open P s) hx).1
  have b := z.indicator {i | 4 ≤ highOrder V i}
  have g := absolute_tail V P s μ dim h hx 4 (by norm_num)
  rw [← a.tsum_eq]
  refine le_trans (tsum_of_norm_bounded b.hasSum ?_) ?_
  · intro i
    simp only [Set.indicator,Set.mem_setOf_eq]
    split
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((character v hv).le i)
    simp
  simpa only [Set.indicator,Set.mem_setOf_eq] using g

#print axioms high_four
#print axioms residual_bound
end YMCS.Torus.WilsonLoop.Marked.High
