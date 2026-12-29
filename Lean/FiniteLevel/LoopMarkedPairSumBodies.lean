import LoopMarkedPairSumFibre
/-!
# Every activated tensor has its stated exact nonempty footprint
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

lemma add_live {S : Finset (Fin n)} {ι : Type} (P : Finset ι) (f : ι → Series (Fin m))
    (h : ∀ i ∈ P, lives e (f i) S) : lives e (∑ i ∈ P, f i) S := by
  intro V k
  by_contra x
  apply k
  rw [entry_sum]
  apply sum_eq_zero
  intro i w
  by_contra y
  exact x (h i w V y)

lemma single_body : lives e (single e i X) {i} := by
  unfold single
  apply add_live
  intro r h V y
  rw [Square.letter,readAtom] at y
  split at y
  next k =>
    have t := congrArg Finsupp.support k
    rw [Panel.key_support,Finsupp.support_single _ (by decide : (1:ℕ) ≠ 0)] at t
    rw [← t,footprint,image_singleton,(here _ _ _).mp h]
  exact (y rfl).elim

lemma plus_support :
    (Finsupp.single r (1:ℕ) + Finsupp.single t (1:ℕ)).support = {r,t} := by
  ext k
  simp only [Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_apply,
    mem_insert,mem_singleton]
  split_ifs <;> simp_all
  grind

lemma cross_body (y : ℝ) : lives e (cross e i j y) {i,j} := by
  unfold cross
  apply add_live
  intro r h
  apply add_live
  intro t k V u
  rw [pairLetter,readAtom] at u
  split at u
  next z =>
    have x := congrArg Finsupp.support z
    rw [Panel.key_support,plus_support] at x
    rw [← x,footprint,image_insert,image_singleton,(here _ _ _).mp h,(here _ _ _).mp k]
  exact (u rfl).elim

#print axioms add_live
#print axioms single_body
#print axioms plus_support
#print axioms cross_body
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

