import LoopMarkedBaseGap
/-!
# Any subset of terminal fillers is an actual mixed matrix background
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


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (i j : Fin n) (D : Fin n → Block) (y : ℝ)
    (p : Panel.Rule n)
variable {h : ℕ}
    (R : Fin h → MatrixAt n) (w : ∀ i j : Fin n, Choice p i j)
variable (x : Fin n) (u : Fin h) (k : Item n h)
open Rod
open NormedSpace
variable (P : Finset (Item n h)) (U : Finset (Fin m))

def sheet (n h : ℕ) : Finset (Item n h) :=
  univ.image (Sum.inl : Fin n → Item n h)

def present (i : Fin n) := if Sum.inl i ∈ P then D i else 1

lemma base_zero (i : Fin n) : level (h:=h) (Sum.inl i) = 0 := rfl

lemma sheet_iff : k ∈ sheet n h ↔ level k = 0 := by
  rcases k with j|⟨u,y⟩ <;> simp [sheet,level]

lemma sheet_sum {A : Type} [AddCommMonoid A] (F : Item n h → A) :
    ∑ k ∈ sheet n h, F k = ∑ j, F (Sum.inl j) :=
  sum_image (fun _ _ _ _ t => Sum.inl.inj t)

lemma subset_sum {A : Type} [AddCommMonoid A] (F : Item n h → A) (g : P ⊆ sheet n h) :
    ∑ k ∈ P, F k = ∑ j, if Sum.inl j ∈ P then F (Sum.inl j) else 0 := by
  rw [← sheet_sum (n:=n) (h:=h) (fun k => if k ∈ P then F k else 0),← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr g]

lemma sheet_zero (g₀ : P ⊆ sheet n h) :
    ∑ k ∈ P, (stock g D p R w k).scalar = 0 := by
  rw [subset_sum P _ g₀]
  simp [stock,filler]

lemma sheet_series (g₀ : P ⊆ sheet n h) :
    ∑ k ∈ P, (stock g D p R w k).series = Panel.background g (present D P) := by
  rw [subset_sum P _ g₀,background]
  apply sum_congr rfl
  intro j _
  change (if Sum.inl j ∈ P then single _ _ (D j-1) else 0) = _
  rw [present]
  split
  · rfl
  simp [single,Square.letter,atom,UniformSpace.Completion.coe_zero]

#print axioms sheet_iff
#print axioms subset_sum
#print axioms sheet_series
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

