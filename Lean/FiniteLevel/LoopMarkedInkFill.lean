import LoopMarkedInkShift
/-!
# Translating an entire alphabet at once in the original noncommutative matrix order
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
namespace Ink
variable {m n : ℕ}

variable (e : Fin m → Fin n × Color × Color) (U : Finset (Fin m))
    (D : Fin n → Block) (F : Series (Fin m))
    (j : Fin m) (z : ℂ)

open NormedSpace
variable (v : Fin m → ℂ)

def filling (i : Fin n) := D i +
  ∑ j ∈ U, if slot e j = i then v j • basis e j else 0

theorem filled :
    readout e D (exp (∑ j ∈ U, Square.letter j (v j)) * F) =
      readout e (filling e U D v) F := by
  induction U using Finset.induction_on generalizing D with
  | empty =>
    have h : filling e ∅ D v = D := by funext i; simp [filling]
    rw [h,sum_empty,NormedSpace.exp_zero,one_mul]
  | @insert j U hj ih =>
    rw [sum_insert hj,NormedSpace.exp_add,mul_assoc,translate,ih]
    congr 2
    funext i
    rw [filling,filling,sum_insert hj]
    by_cases h : i = slot e j
    · subst i
      rw [changeOne,Function.update_self,if_pos rfl,add_assoc]
    rw [changeOne,Function.update_of_ne h,if_neg (Ne.symm h),zero_add]

lemma constant : readout e D 1 = closure D := by
  have y : test e ∅ D = D := by funext i; simp [test,piece,localSet]
  rw [readout,collect_eval,sum_eq_single_of_mem ∅ (mem_univ _) _,
    Square.key_empty,show (1 : Series (Fin m)) = atom 0 1 by
      rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],readAtom,
    if_pos rfl,mul_one,weight,y]
  intro U _ h
  have k : (0 : Fin m →₀ ℕ) ≠ Square.key U := by
    rw [← Square.key_empty]
    exact fun b => h (Square.key_unique b.symm)
  rw [show (1 : Series (Fin m)) = atom 0 1 by
    rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],
    readAtom,if_neg k,mul_zero]

#print axioms filled
#print axioms constant
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
