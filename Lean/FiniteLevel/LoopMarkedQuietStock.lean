import LoopMarkedQuietEmpty
/-!
# The non-arc packets for two disjoint Wilson traces obey the vacancy criterion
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


variable (i j : Fin (n+m)) (a : Axis)
    {d : ℕ+} (g : Fin r ≃ Fin (4*(n+m)) × Fin d.val)
    (w : ∀ i j, Choice (twoTrace n m) i j)

lemma blank_single (x : Fin n) {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val) :
    single (Panel.labels e) x ((1 : Fin n → Block) x - 1) = 0 := by
  apply norm_le_zero_iff.mp
  exact (single_norm _ _ _).trans (by simp)

lemma blank_cost (x : Fin n) {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val) :
    (filler e x 1).cost = 0 := by
  rw [filler]
  simp only [blank_single,norm_zero]

variable (y : Within (n:=n) (o:=m) w)

include y in
lemma cross_zero (b : ¬ (w i j).claimed) (z : ℝ) :
    Rod.Quiet (twoTrace n m) (Panel.factor d) (couple g z (w i j)) := by
  have h := mt (y i j).2 b
  have q : i ≠ j := by intro a; subst j; exact h Iff.rfl
  constructor
  · change (w i j).amount z = 0
    rw [Choice.amount,if_neg (fun u => b u.1)]
  change Panel.decode _ _ _ 1 (cross (Panel.labels g) i j z) = 0
  rw [empty_read,separated,map_smul,map_sum]
  refine (congrArg (fun u : ℂ => (z/2:ℝ) • u) (sum_eq_zero ?_)).trans (smul_zero _)
  intro a _
  rw [at_two i j (generator a) (generator a) g (twoTrace n m) ∅ q
    (by simp [footprint]) (by simp [footprint]),empty_test,apart_trace _ _ _ h,mul_zero]

include y in
theorem two_quiet {h : ℕ} (R : Fin h → MatrixAt (n+m)) (k : Item (n+m) h)
    (b : ¬ settled (twoTrace n m) w k) :
    Rod.Quiet (twoTrace n m) (Panel.factor d) (stock g 1 (twoTrace n m) R w k) ∧
      (stock g 1 (twoTrace n m) R w k).body.card ≤ 2 := by
  rcases k with x|⟨u,x|⟨i,j⟩⟩
  · refine ⟨⟨rfl,?_⟩,by simp [stock,filler]⟩
    rw [stock,filler]
    simp only [blank_single,map_zero]
  · exact False.elim (b trivial)
  exact ⟨cross_zero i j g w y b (R u i j),by
    change ({i,j} : Finset (Fin (n+m))).card ≤ 2
    exact (card_insert_le _ _).trans (by simp)⟩

#print axioms blank_cost
#print axioms cross_zero
#print axioms two_quiet
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

