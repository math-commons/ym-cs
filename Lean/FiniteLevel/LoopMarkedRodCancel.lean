import LoopMarkedRodExpand
/-!
# Vanishing of all higher powers in a marked Wilson contraction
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
variable {S : Finset (Fin n)} (h : lives e F S) (k : S.Nonempty)

include h k in
theorem twice :
    node p a e U (F*(F*G)) = 0 := by
  rw [node_sum]
  apply sum_eq_zero
  intro V _
  by_cases y : entry (Square.key V) F = 0
  · rw [y,zero_mul]
  rw [conflict _ _ _ _ _ _ h, mul_zero]
  rw [Rod.enlarged,h V y]
  obtain ⟨i,b⟩ := k
  exact Finset.not_disjoint_iff.mpr ⟨i,mem_union_right _ b,b⟩

include h k in
theorem activate :
    node p a e U (exp F * G) = node p a e U G + node p a e U (F*G) := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  have b := (node p a e U).hasSum
    ((expSeries_summable' (𝕂:=ℝ) F).hasSum.mul_right G)
  rw [← b.tsum_eq,tsum_eq_sum (s:={0,1})]
  · simp
  intro j x
  have g : j ≠ 0 ∧ j ≠ 1 := by simpa using x
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  rw [pow_add,pow_two,smul_mul_assoc,map_smul,mul_assoc,mul_assoc,twice _ _ _ _ _ _ h k,
    smul_zero]

#print axioms twice
#print axioms activate
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

