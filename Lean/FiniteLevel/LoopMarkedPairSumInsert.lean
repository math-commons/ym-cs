import LoopMarkedPairSumAppend
/-!
# A matrix inserted into an arbitrary multilinear rule exactly once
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


variable (e : Fin m → Fin n × Color × Color) (i j : Fin n)
    (A : Fin n → Fin n → ℝ) (D : Fin n → Block) (X Y : Block)
    (r t : Fin m) (z : ℂ)
variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
variable (p : Panel.Rule n) (U : Finset (Fin m)) (a : ℂ)
    (y : ℝ)

lemma build_linear (f : Block →ₗ[ℂ] ℂ) :
    ∑ r ∈ fibre (Panel.labels g) i,
      (Panel.factor d * X (Ink.left (Panel.labels g) r) (Ink.right (Panel.labels g) r)) *
        f (Ink.basis (Panel.labels g) r) = f X := by
  have t := congrArg f (build i X g)
  simpa only [map_sum,map_smul,smul_eq_mul] using t

theorem at_one (h : i ∉ footprint (Panel.labels g) U) :
    Rod.node p (Panel.factor d) (Panel.labels g) U (single (Panel.labels g) i X) =
      Panel.factor d ^ U.card * put i (Ink.test (Panel.labels g) U 1) p X := by
  rw [single,map_sum,← build_linear i X g,Finset.mul_sum]
  apply sum_congr rfl
  intro r w
  have z := no_tag _ _ _ _ h w
  rw [← mul_one (Square.letter r _),letter_action,if_neg z,Rod.baseline,Panel.weighted,
    card_insert_of_notMem z,pow_succ,tagged _ _ _ _ h w]
  dsimp [put]
  ring

lemma one_filler (h : i ∉ footprint e U) :
    put i (Ink.test e U 1) p 1 = p.fn (Ink.test e U 1) := by
  have a : pinned i (Ink.test e U 1) 1 = Ink.test e U 1 := by
    rw [pinned,← pin_unit _ _ _ h, Function.update_eq_self]
  exact congrArg p.fn a

theorem balanced_single (h : i ∉ footprint (Panel.labels g) U) :
    Rod.node p (Panel.factor d) (Panel.labels g) U (single (Panel.labels g) i (z • (1:Block))) =
      z * Rod.node p (Panel.factor d) (Panel.labels g) U 1 := by
  rw [at_one _ _ _ _ _ h,map_smul,smul_eq_mul,one_filler _ _ _ _ h,
    Rod.baseline,Panel.weighted,mul_left_comm]

#print axioms build_linear
#print axioms at_one
#print axioms one_filler
#print axioms balanced_single
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

