import LoopMarkedCoverPatch
/-!
# An exponential shell bound centered at any physical slot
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


variable {l : ℕ+} {σ μ κ τ ξ : ℝ} (p : Panel.Rule n)
    (w : ∀ i j : Fin n, Choice p i j)
    (q : Fin n → Site (fine l M))
    (A : MatrixAt n) (i j x : Fin n)
variable {L B : ℝ} {u : Fin n → Axis} (g : Row σ q A L)
    (mu : 0 < μ) (multi : Multiplicity q u B) (b : 0 ≤ B)

def kernelAt (l : ℕ+) (μ : ℝ) (x y : Site (fine l M)) :=
  Real.exp (-μ*dist (scaledSite l x) (scaledSite l y))

include mu in
lemma center_sum (x : Site (fine l M)) :
    ∑ j, kernelAt l μ x j ≤ siteFee l μ := by
  let f (j : Site (fine l M)) := ((0:Fin 1),Ward.Path.offset x j)
  have a : Function.Injective f := fun i j h => WilsonFree.offset_inj _ (Prod.mk.inj h).2
  let d (j : Site (fine l M)) := dist (locate x) (locate j)
  have h := YMCS.RootCount.shells (μ := μ*(1/l.val)) (c := 0) (by positivity) d f a (by
    intro j s
    unfold d
    rw [add_zero,dist_comm]
    exact (actualGrid (fine l M)).axis _ _ _)
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro j _
  rw [kernelAt,scaledSite,scaledSite,Ward.Path.scaled (by positivity)]
  unfold d
  congr 1
  ring

include mu multi b in
theorem counted_shell :
    ∑ i, kernelAt l μ (q x) (q i) ≤ 3*B*siteFee l μ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (center_sum mu (q x)) (by positivity))
  rw [← sum_fiberwise_of_maps_to' (t:=univ) (g:=q) (fun _ _ => mem_univ _)
    (kernelAt l μ (q x)),mul_sum]
  apply sum_le_sum
  intro j _
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (multi.site _) (Real.exp_pos _).le

#print axioms kernelAt
#print axioms center_sum
#print axioms counted_shell
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

