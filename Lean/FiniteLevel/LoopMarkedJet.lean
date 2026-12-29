import LoopMarkedHomogeneous

/-!
# Multiplicity-by-multiplicity identity of discounted and physical coefficients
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

include dim row hx in
theorem jet_eq :
    jet V P s μ B x = coeff V (twice P s) μ B x := by
  let d := jet V P s μ B x
  let c := coeff V (twice P s) μ B x
  obtain ⟨a,_,b⟩ := coefficients V (twice P s) μ dim row (still_open P s) hx
  have z : YMCS.Isolation.Vanishes (fun i => d i - c i) := by
    intro u hu
    have h : ∀ i, ‖u i‖ ≤ 1 := fun i => (hu i).le
    simpa only [mul_sub,sub_self,d,c] using ((realized V P s μ dim row hx u h).2.2.sub
      (b u h).2.2)
  have y : Summable (fun i => ‖d i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ =>
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
      (weighted V P s μ dim row hx).1
  have h : Summable (fun i => ‖d i - c i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _) (y.add a)
  exact funext fun i => sub_eq_zero.mp (YMCS.Isolation.unique z h i)

include dim row hx in
theorem actual_weighted :
    let g := fun m => (2:ℝ) ^ highOrder V m * ‖coeff V (twice P s) μ B x m‖
    Summable g ∧ (∑' m, g m) ≤ 1 := by
  rw [← jet_eq V P s μ dim row hx]
  exact weighted V P s μ dim row hx

#print axioms jet_eq
#print axioms actual_weighted
end YMCS.Torus.WilsonLoop.Marked.High
