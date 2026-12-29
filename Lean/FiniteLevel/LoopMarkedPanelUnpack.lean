import LoopMarkedPanelNames
/-!
# Full matrix insertion jointly with arbitrary series remainders
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable

open scoped Matrix.Norms.L2Operator
open Matrix
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val) (p : Rule n)
    (D : Fin n → Block) (F : Series (Fin m))
open NormedSpace

def background := ∑ j, Square.letter j (gradient g D j)
def ruleAt := decode p (factor d) (labels g) D

theorem unpack_all :
    ruleAt g p 1 (exp (background g D) * F) = ruleAt g p D F := by
  rw [ruleAt,background,scale_fill,insert_repeat,ruleAt]

theorem evaluate_all : ruleAt g p 1 (exp (background g D)) = p.fn D := by
  rw [← mul_one (exp (background g D)),unpack_all,ruleAt,blank]

theorem terminal_bound (b : ∀ i, ‖D i‖ ≤ 1) :
    ‖ruleAt g p 1 (exp (background g D) * F)‖ ≤ ‖F‖ := by
  rw [unpack_all]
  exact decode_bound _ _ _ _ _ (factor_bound d) b

theorem compensated (U : Finset (Fin m)) (b : ∀ i, ‖D i‖ ≤ 1) :
    (d.val:ℝ)^U.card * ‖weighted p (factor d) (labels g) U D‖ ≤ 1 := by
  have x := weighted_norm p (factor d) (labels g) U D b
  refine (mul_le_mul_of_nonneg_left x (by positivity)).trans ?_
  rw [factor_norm,← mul_pow,mul_inv_cancel₀ (by exact_mod_cast d.ne_zero),one_pow]

#print axioms unpack_all
#print axioms evaluate_all
#print axioms terminal_bound
#print axioms compensated
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

