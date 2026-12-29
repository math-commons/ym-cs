import LoopMarkedRodAction
/-!
# Finite layers of hard-core activities with independently normalized scalar parts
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
namespace Rod
open Ink (slot)
open Panel
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U V : Finset (Fin m)) (F G H : Series (Fin m))
open NormedSpace

structure Piece (e : Fin m → Fin n × Color × Color) where
  series : Series (Fin m)
  body : Finset (Fin n)
  hull : Finset (Fin n)
  inside : body ⊆ hull
  active : body.Nonempty
  exactly : lives e series body
  scalar : ℂ
  cost : ℝ
  bound : ‖series‖ ≤ cost
  trace : ‖scalar‖ ≤ cost

variable {e} {ι : Type} (s : ι → Piece e) (P Q : Finset ι) (i : ι)

lemma Piece.nn (x : Piece e) : 0 ≤ x.cost := (norm_nonneg _).trans x.bound

def process : States m := fun U =>
  Complex.exp (-(∑ i ∈ P, (s i).scalar)) *
    node p a e U (exp (∑ i ∈ P, (s i).series))

theorem base : process p a s ∅ U = Panel.weighted p a e U 1 := by
  rw [process,sum_empty,sum_empty,NormedSpace.exp_zero,neg_zero,Complex.exp_zero,one_mul,baseline]

lemma apply_piece :
    act F (process p a s P) U =
      Complex.exp (-(∑ i ∈ P, (s i).scalar)) *
        node p a e U (F*exp (∑ i ∈ P, (s i).series)) :=
  act_node p a e _ _ _ _

theorem step (h : i ∉ P) :
    process p a s (insert i P) U = Complex.exp (-(s i).scalar) *
      (process p a s P U + act (s i).series (process p a s P) U) := by
  rw [apply_piece,process,process,sum_insert h,sum_insert h,neg_add,Complex.exp_add,
    NormedSpace.exp_add,activate _ _ _ _ _ _ (s i).exactly (s i).active]
  ring

#print axioms Piece.nn
#print axioms base
#print axioms apply_piece
#print axioms step
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

