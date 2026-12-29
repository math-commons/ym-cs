import LoopMarkedPairSumParts
/-!
# Counting matrix tags and inserting the exact stationary background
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

theorem code_card : (fibre (Ink.code n) i).card = 4 := by
  have h : fibre (Ink.code n) i =
      (({i} : Finset (Fin n)) ×ˢ (univ : Finset (Color × Color))).map
        (Ink.code n).symm.toEmbedding := by
    ext r
    rw [here,mem_map_equiv,mem_product,mem_singleton]
    simp [slot]
  rw [h,card_map,card_product,card_singleton,one_mul,card_univ]
  decide

theorem card : (fibre (Panel.labels g) i).card = 4*d.val := by
  have h : fibre (Panel.labels g) i =
      ((fibre (Ink.code n) i) ×ˢ (univ : Finset (Fin d.val))).map g.symm.toEmbedding := by
    ext r
    simp [fibre,slot,Panel.labels]
  rw [h,card_map,card_product,code_card,card_univ,Fintype.card_fin]

lemma gradient_at (h : r ∈ fibre (Panel.labels g) i) :
    Panel.gradient g D r = (D i - 1) (Ink.left (Panel.labels g) r) (Ink.right (Panel.labels g) r) := by
  rw [← (here _ _ _).mp h]
  rfl

theorem background :
    Panel.background g D = ∑ i, single (Panel.labels g) i (D i - 1) := by
  rw [Panel.background,order (Panel.labels g)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j h
  rw [gradient_at _ _ _ _ h]

#print axioms code_card
#print axioms card
#print axioms gradient_at
#print axioms background
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

