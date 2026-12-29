import LoopMarkedPairSumWitness
/-!
# An exponential row bound on the uncontracted Gram coefficients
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


variable {l : ℕ+} {ε δ : ℝ} (e : Fin m → Fin n × Color × Color)
    (U : Fin n → Model l M ε δ) (A B : Fin n → Fin n → ℝ)
variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (q : Fin n → Site (fine l M)) {σ : ℝ} (hσ : 0 ≤ σ)
    (Y : Series (Var M m)) {b r : ℝ}
    (h : ∀ i, cost (leaves hσ (q ∘ slot (Panel.labels g)) i) (touch (Slot.labels M i) Y) ≤ b)
    (k : Calculated (q ∘ slot (Panel.labels g)) (Ink.left (Panel.labels g))
      (Ink.right (Panel.labels g)) (U ∘ slot (Panel.labels g)) Y hσ r) (i j : Fin n)

def distance (i j : Fin n) := dist (scaledSite l (q i)) (scaledSite l (q j))

def Row (σ : ℝ) (q : Fin n → Site (fine l M)) (A : Fin n → Fin n → ℝ)
    (c : ℝ) : Prop :=
  ∀ i, (∑ j, Real.exp (σ * distance q i j) * |A i j|) ≤ c

include h k in
theorem gram_row : Row σ q (gram U) (2*(b+r)) := by
  intro i
  let f := fun j => some (Panel.index g j)
  have inj : Function.Injective f := (Option.some_injective _).comp (tagged_inj g)
  let x := slot (Panel.labels g)
  let a := Ink.left (Panel.labels g)
  let c := Ink.right (Panel.labels g)
  let w := leaves hσ (q ∘ x) (Panel.index g i)
  let y := predicted (singleEntry (U ∘ x) a c) (fullPair (U ∘ x) a c) (Panel.index g i)
  let AA j := w.val (Slot.key M (Panel.index g i) j) * ‖y j‖
  have u : (∑ j ∈ univ.image f, AA j) ≤ b+r :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))).trans
      (bill _ _ _ _ Y hσ h k _)
  rw [sum_image inj.injOn] at u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u zero_le_two)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have z : w.val (Slot.key M (Panel.index g i) (f j)) = Real.exp (σ * distance q i j) := by
    dsimp only [f,w,x]
    rw [distance_weight]
    simp [Panel.index_slot,distance]
  dsimp only [AA]
  rw [z,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (detects U g i j) (Real.exp_pos _).le

#print axioms Row
#print axioms gram_row
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

