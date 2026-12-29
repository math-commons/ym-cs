import LoopMarkedPairSumNorm
/-!
# Linearization in one physical slot and exact reconstruction from its repeated tags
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

def pinned (X : Block) := Function.update D i X

lemma pinned_at : pinned i D X i = X := Function.update_self ..

lemma pinned_off (h : j ≠ i) : pinned i D X j = D j := Function.update_of_ne h _ _

def put : Block →ₗ[ℂ] ℂ where
  toFun X := p.fn (pinned i D X)
  map_add' X Y := by
    simpa only [one_mul] using p.add 1 (pinned i D (X+Y)) (pinned i D X)
      (pinned i D Y) i (by simp [pinned_at]) (fun j h => by simp [pinned_off _ _ _ _ h])
  map_smul' z X := by
    have h := p.add z (pinned i D (z • X)) (pinned i D 0)
      (pinned i D X) i (by simp [pinned_at]) (fun j h => by simp [pinned_off _ _ _ _ h])
    have u := p.add 1 (pinned i D 0) (pinned i D 0) (pinned i D 0) i
      (by simp [pinned_at]) (fun _ _ => ⟨rfl,rfl⟩)
    rw [one_mul] at u
    rw [h,show p.fn (pinned i D 0) = 0 from
      (add_left_cancel ((add_zero _).trans u)).symm,zero_add]
    rfl

lemma build :
    ∑ r ∈ fibre (Panel.labels g) i,
      (Panel.factor d * X (Ink.left (Panel.labels g) r) (Ink.right (Panel.labels g) r)) •
        Ink.basis (Panel.labels g) r = X := by
  let A := fun _ : Fin n => X + 1
  have u := congrFun (Panel.insert_repeat g A) i
  rw [Ink.filling,← sum_filter] at u
  refine Eq.trans ?_ (show ∑ r ∈ fibre (Panel.labels g) i,
      (Panel.factor d * Panel.gradient g A r) • Ink.basis (Panel.labels g) r = X by
    apply add_left_cancel (a:=(1:Block))
    exact u.trans (add_comm X 1))
  apply sum_congr rfl
  intro r h
  rw [gradient_at _ _ _ _ h]
  simp [A]

#print axioms put
#print axioms build
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

