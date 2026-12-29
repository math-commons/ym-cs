import LoopMarkedRodPiece
/-!
# Clearing a containing interval cancels the full normalized insertion there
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

def Balanced (c : Piece e) : Prop :=
  ∀ U, Disjoint (footprint e U) c.hull →
    node p a e U c.series = c.scalar * node p a e U 1

variable (c : Piece e)
    (h : Balanced p a c) (w : Disjoint (footprint e U) c.hull)
    (k : ∀ j ∈ P, Disjoint (s j).body c.hull)

include h w k in
lemma open_cancel :
    node p a e U (c.series * exp (∑ j ∈ P, (s j).series)) =
      c.scalar * node p a e U (exp (∑ j ∈ P, (s j).series)) := by
  induction P using Finset.induction_on generalizing U with
  | empty =>
    rw [sum_empty,NormedSpace.exp_zero,mul_one]
    exact h U w
  | @insert j R hj ih =>
    have y : ∀ i ∈ R, Disjoint (s i).body c.hull :=
      fun i g => k i (mem_insert_of_mem g)
    rw [sum_insert hj,NormedSpace.exp_add,mul_left_comm c.series,
      activate _ _ _ _ _ _ (s j).exactly (s j).active,
      activate _ _ _ _ _ _ (s j).exactly (s j).active,
      ih U w y,mul_add]
    congr 1
    rw [node_sum,node_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro V _
    by_cases z : entry (Square.key V) (s j).series = 0
    · rw [z,zero_mul,zero_mul,mul_zero]
    have g : Disjoint (footprint e (U ∪ V)) c.hull := by
      rw [enlarged,(s j).exactly V z]
      exact Finset.disjoint_union_left.mpr ⟨w,k j (mem_insert_self ..)⟩
    rw [ih _ g y,mul_left_comm]

include h w k in
theorem clear :
    act c.series (process p a s P) U = c.scalar * process p a s P U := by
  rw [apply_piece,process,open_cancel p a U s P c h w k,mul_left_comm]

#print axioms Balanced
#print axioms open_cancel
#print axioms clear
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

