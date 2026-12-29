import LoopMarkedDifference

/-!
# Leading order of a changed logarithmic deletion ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} {d : (α →₀ ℕ) → ℕ}
    {v w : YMCS.Evaluation.Value (α →₀ ℕ)} {n : ℕ}
    (add : ∀ i j, d (i+j) = d i + d j) (zero : d 0 = 0)
    {X Y : Taylor α} {z u : ℂ}
open YMCS.Curvature.Jet
variable {ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (p q : α → ℂ) (hp : ∀ a, ‖p a‖ ≤ 1) (hq : ∀ a, ‖q a‖ ≤ 1)
variable [LinearOrder ι] [Fintype ι] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (B : Finset ι) (live : IsUnit (high (label V) P μ B))
variable (x : ι) (hx : x ∈ B)
    (base : SameBelow V P p q μ B n)
    (off : SameBelow V P p q μ (B.erase x) (n+1))

def integralChange (n : ℕ) :=
  ∫ X, band V P p B n X - band V P q B n X ∂YMCS.Conditioned.product μ (P.δ/P.t)

include dim row hx hp hq base off

theorem change_lead :
    HasSum (fun m => if highOrder V m ≤ n then
      (power p m - power q m) * coeff V P μ B x m else 0)
      (integralChange V P p q μ B n) := by
  obtain ⟨i,j,k,_⟩ := YMCS.CountableRows.ratio (label V) P μ dim (Occurrence.retain V P row) hx
  have a := retain_below V P p q hp hq μ row _ i base
  have b := retain_below V P p q hp hq μ row _ j off
  obtain ⟨u,z⟩ := deletion_change (order_add V) (order_zero V) a b j
    (mass_begin V P p hp μ row _ i).1 (mass_begin V P q hq μ row _ i).1
    (mass_begin V P p hp μ row _ j).1 (mass_begin V P q hq μ row _ j).1 k
  rw [integrated V P p q hp hq μ row _ i base _ le_rfl] at z
  rw [integralChange,← z]
  exact u.leading

theorem change_before_next (sl : P.t < P.u) (odd : Odd (n+1)) :
    HasSum (fun m => if highOrder V m < n+2 then
      (power p m - power q m) * coeff V P μ B x m else 0)
      (integralChange V P p q μ B n) := by
  refine (change_lead V P p q hp hq μ dim row B x hx base off).congr_fun ?_
  intro m
  by_cases h : highOrder V m = n+1
  · simp [coeff_odd V P m μ dim row hx sl (h.symm ▸ odd)]
  simp only [show highOrder V m < n+2 ↔ highOrder V m ≤ n by omega]

#print axioms change_lead
#print axioms change_before_next
end YMCS.Torus.WilsonLoop.Marked.High

