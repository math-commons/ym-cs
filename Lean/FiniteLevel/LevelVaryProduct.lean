import LevelInnerCommon
import HistoryInteraction
/-!
# Varying a product on the half polydisc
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

theorem product_half {J : Type} (s : Finset J) {u v : J → ℂ} (he : 0 ≤ ε)
    (hu : ∀ i, ‖u i‖ ≤ 1/2) (hv : ∀ i, ‖v i‖ ≤ 1/2)
    (hd : ∀ i, ‖u i - v i‖ ≤ ε) :
    ‖(∏ i ∈ s, u i) - ∏ i ∈ s, v i‖ ≤ 2 * ε := by
  induction s using Finset.induction_on with
  | empty => simp; positivity
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    let p := ∏ j ∈ s, u j
    let q := ∏ j ∈ s, v j
    have hq : ‖q‖ ≤ 1 := by
      rw [show q = ∏ j ∈ s, v j from rfl,norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) fun j _ => (hv j).trans (by norm_num)
    change ‖u i * p - v i * q‖ ≤ _
    rw [show u i * p - v i * q = u i * (p-q) + (u i-v i)*q by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul (hu i) ih (norm_nonneg _) (by norm_num))
      (mul_le_mul (hd i) hq (norm_nonneg _) he)).trans_eq (by ring)

#print axioms product_half

end YMCS.Level.PureGuard
