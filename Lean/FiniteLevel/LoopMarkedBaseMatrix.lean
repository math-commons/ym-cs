import LoopMarkedBaseSheets
/-!
# Exact seeded contraction at arbitrary marked contacts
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
namespace PairSum
open Ink (slot)
open Rod (Piece lives footprint)
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (i j : Fin n) (D : Fin n → Block) (y : ℝ)
    (p : Panel.Rule n)
variable {h : ℕ}
    (R : Fin h → MatrixAt n) (w : ∀ i j : Fin n, Choice p i j)
variable (x : Fin n) (u : Fin h) (k : Item n h)
open Rod
open NormedSpace
variable (P : Finset (Item n h)) (U : Finset (Fin m))

lemma node_at :
    node p (Panel.factor d) (Panel.labels g) U (exp (Panel.background g D)) =
      Panel.weighted p (Panel.factor d) (Panel.labels g) U D := by
  rw [exact_node,mul_comm]
  change Panel.ruleAt _ _ _ _ = _
  rw [Panel.unpack_all,Panel.ruleAt,Panel.decode,collect_eval,
    sum_eq_single_of_mem U (mem_univ _) _,readAtom,if_pos rfl,mul_one]
  intro V _ q
  rw [readAtom,if_neg (fun x => q (Square.key_unique x.symm)),mul_zero]

lemma state_at (g₀ : P ⊆ sheet n h) :
    process p (Panel.factor d) (stock g D p R w) P U =
      Panel.weighted p (Panel.factor d) (Panel.labels g) U (present D P) := by
  rw [process,sheet_zero _ _ _ _ _ _ g₀,sheet_series _ _ _ _ _ _ g₀,
    neg_zero,Complex.exp_zero,one_mul,node_at]

lemma complete_at :
    process p (Panel.factor d) (stock g D p R w) (sheet n h) ∅ = p.fn D := by
  have y : present D (sheet n h) = D := by
    funext i
    rw [present,if_pos ((sheet_iff _).mpr rfl)]
  rw [process,sheet_zero _ _ _ _ _ _ le_rfl,sheet_series _ _ _ _ _ _ le_rfl,y,
    neg_zero,Complex.exp_zero,one_mul,exact_node,Square.key_empty,
    show (atom (0:Fin m →₀ ℕ) 1 : Series (Fin m)) = 1 by
      rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],one_mul]
  exact Panel.evaluate_all _ _ _

#print axioms node_at
#print axioms state_at
#print axioms complete_at
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

