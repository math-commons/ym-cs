import LoopMarkedPairSumBoth
/-!
# Factorization of the physical pair into three ordered generator insertions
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

def pulse (a : Axis) (r : Fin m) :=
  Square.letter r (generator a (Ink.left e r) (Ink.right e r))

lemma paired :
    pairLetter r t ((y:ℂ)*casimir (Ink.left e r) (Ink.right e r)
      (Ink.left e t) (Ink.right e t)/2) =
    (y/2:ℝ) • ∑ a, pulse e a r * pulse e a t := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with x hx
  have h := rc_unit hx
  change ev (rc x) _ = ev (rc x) _
  rw [ev_eq _ h,pairLetter,Slot.read_atom,ev_eq _ h,map_smul,map_sum,Value.prod,Complex.real_smul,casimir]
  simp only [pulse,Square.letter,map_mul,Slot.read_atom]
  push_cast
  rw [mul_sum,Finset.sum_div,mul_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  ring

lemma separated :
    cross e i j y = (y/2:ℝ) • ∑ a, single e i (generator a) * single e j (generator a) := by
  rw [cross]
  simp_rw [paired,← Finset.smul_sum]
  congr 1
  simp_rw [single,sum_mul,mul_sum]
  rw [sum_comm (s:=univ) (t:=fibre e i)]
  apply sum_congr rfl
  intro r _
  exact sum_comm

lemma diagonal_zero : Rod.node p a e U (cross e i i y) = 0 := by
  rw [separated,map_smul,map_sum]
  simp only [at_same,sum_const_zero,smul_zero]

#print axioms paired
#print axioms separated
#print axioms diagonal_zero
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

