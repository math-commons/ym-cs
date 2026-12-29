import LoopMarkedRodOrdered
/-!
# The normalized operator bound for arbitrary absolute series spectators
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
variable {e} {ι : Type} (s : ι → Piece e) (P Q : Finset ι) (i : ι)
variable (J : Finset ι) (d : ℕ+) (level : ι → ℕ) (debt : ι → ℝ)
variable {s J d level debt} (t : Budget p (Panel.factor d) s J d level debt)

def discount (s : ι → Piece e) (Q : Finset ι) :=
  Complex.exp (-(∑ i ∈ Q, (s i).scalar))

include t in
theorem Budget.control (h : Q ⊆ J) :
    ‖discount s Q * Panel.decode p (Panel.factor d) e 1
      (exp (∑ i ∈ Q, (s i).series) * F)‖ ≤ Real.exp (∑ i ∈ J, debt i) * ‖F‖ := by
  rw [mul_comm (exp _),contact_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  have g := AbsoluteSeries.selection F (univ.image Square.key)
  rw [sum_image Square.key_unique.injOn] at g
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro U _
  rw [mul_left_comm,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (t.all p U Q h) (norm_nonneg _)

include t in
theorem Budget.unit (h : Q ⊆ J) :
    ‖discount s Q * Panel.decode p (Panel.factor d) e 1
      (exp (∑ i ∈ Q, (s i).series))‖ ≤ Real.exp (∑ i ∈ J, debt i) := by
  have a := t.all p ∅ Q h
  rw [process,exact_node,Square.key_empty,show (atom (0:Fin m →₀ ℕ) 1 : Series (Fin m)) = 1 by
    rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],one_mul] at a
  exact a

#print axioms discount
#print axioms Budget.control
#print axioms Budget.unit
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

