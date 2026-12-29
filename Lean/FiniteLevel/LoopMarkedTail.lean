import LoopMarkedJet

/-!
# Unconditional high-degree tails for clipped deletion logarithms at the enlarged row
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

open YMCS.Marked.Rows
variable (s : Spare P) [LinearOrder ι] [Fintype ι] [Countable α]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V (twice P s))
    {B : Finset ι} {x : ι} (hx : x ∈ B)

def ceiling (δ : ℝ) := Real.exp 1 * 4194304 * 16^3 / 4 / δ

def expense (δ : ℝ) (D : ℕ) := reserve (ceiling δ) 10 D

lemma ceiling_pos {δ : ℝ} (h : 0 < δ) : 0 < ceiling δ := by
  unfold ceiling
  positivity

lemma jetFee_le : jetFee P ≤ ceiling P.δ := by
  have h := P.tp.trans_le P.td
  rw [ceiling,le_div_iff₀ h]
  calc
    jetFee P * P.δ = (Real.exp 1 * 4194304 * 16^3) * (P.C * P.δ / P.r) := by
      unfold jetFee
      ring
    _ ≤ (Real.exp 1 * 4194304 * 16^3) * (1/4) :=
      mul_le_mul_of_nonneg_left P.ball (by positivity)
    _ = _ := by ring

include dim row hx in
theorem enlarged_layer {n : ℕ} (hn : 0 < n) :
    layer (highOrder V) (inflated V P s μ B x) n ≤
      (ceiling P.δ * P.t * (n:ℝ)^10)^n := by
  have h := layer_bound (boost V) (half P s) μ dim (row_boost V P s row) hx (half_slack P s) hn
  refine h.trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg
    (jetFee_pos (half P s)).le P.tp.le) (by positivity)) ?_ n)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (jetFee_le (half P s)) P.tp.le) (by positivity)

include dim row hx in
theorem absolute_tail (D : ℕ) (pos : 0 < D) :
    (∑' i, if D ≤ highOrder V i then ‖coeff V (twice P s) μ B x i‖ else 0) ≤
      expense P.δ D * P.t^D := by
  rw [← jet_eq V P s μ dim row hx]
  exact local_tail V P s μ dim row hx (ceiling_pos (P.tp.trans_le P.td)).le D 10
    (fun _ hn => enlarged_layer V P s μ dim row hx (pos.trans_le hn))

#print axioms ceiling_pos
#print axioms jetFee_le
#print axioms enlarged_layer
#print axioms absolute_tail
end YMCS.Torus.WilsonLoop.Marked.High
