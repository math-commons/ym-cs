import LevelVarySite
/-!
# One and two additional local factors in a product
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
lemma product_one (s : Finset ι) (h : 1 ≤ s.card) (v : ∀ i, ‖f i‖ ≤ 1/2) (w : ∀ i, ‖f i‖ ≤ b) :
    ‖∏ i ∈ s, f i‖ ≤ b := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  rw [← mul_prod_erase s f hi,norm_mul,norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (w i)
  exact prod_le_one (fun _ _ => norm_nonneg _) fun j _ => (v j).trans (by norm_num)

lemma product_two (s : Finset ι) (h : 2 ≤ s.card) (v : ∀ i, ‖f i‖ ≤ 1/2) (w : ∀ i, ‖f i‖ ≤ b) :
    ‖∏ i ∈ s, f i‖ ≤ b^2 := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
  rw [← mul_prod_erase s f hi,norm_mul,sq]
  exact mul_le_mul (w i) (product_one _ (by rw [card_erase_of_mem hi]; omega) v w)
    (norm_nonneg _) ((norm_nonneg _).trans (w i))

#print axioms product_one
#print axioms product_two

end Higher

end YMCS.Level.PureGuard
