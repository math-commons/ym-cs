import LoopMarkedPanelShift
/-!
# Translation with per-tag scale and a general multilinear readout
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


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U : Finset (Fin m)) (D : Fin n → Block) (F : Series (Fin m))
    (j : Fin m) (z : ℂ)
open NormedSpace
variable (v : Fin m → ℂ)

theorem scale_fill:
    decode p a e D (exp (∑ j ∈ U, Square.letter j (v j)) * F) =
      decode p a e (filling e U D (fun j => a * v j)) F := by
  induction U using Finset.induction_on generalizing D with
  | empty =>
    have h : filling e ∅ D (fun j => a * v j) = D := by funext i; simp [filling]
    rw [h,sum_empty,NormedSpace.exp_zero,one_mul]
  | @insert j U hj ih =>
    rw [sum_insert hj,NormedSpace.exp_add,mul_assoc,decode_shift,ih]
    congr 2
    funext i
    rw [filling,filling,sum_insert hj]
    by_cases h : i = slot e j
    · subst i
      rw [changeOne,Function.update_self,if_pos rfl,add_assoc]
    rw [changeOne,Function.update_of_ne h,if_neg (Ne.symm h),zero_add]

lemma blank : decode p a e D 1 = p.fn D := by
  have y : Ink.test e ∅ D = D := by funext i; simp [Ink.test,Ink.piece,localSet]
  rw [decode,collect_eval,sum_eq_single_of_mem ∅ (mem_univ _) _,
    Square.key_empty,show (1 : Series (Fin m)) = atom 0 1 by
      rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],readAtom,
    if_pos rfl,mul_one,weighted,y,card_empty,pow_zero,one_mul]
  intro U _ h
  have k : (0 : Fin m →₀ ℕ) ≠ Square.key U := by
    rw [← Square.key_empty]
    exact fun b => h (Square.key_unique b.symm)
  rw [show (1 : Series (Fin m)) = atom 0 1 by
    rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],
    readAtom,if_neg k,mul_zero]

#print axioms scale_fill
#print axioms blank
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

