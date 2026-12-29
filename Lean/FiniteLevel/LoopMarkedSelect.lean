import LoopMarkedSquareProduct
/-!
# Identity offsets can be recovered by a single contractive selection of squarefree coefficients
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
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
open scoped YMCS.AbsoluteSeries
open NormedSpace
namespace Square
variable (U V : Finset (Fin n)) (i : Fin n) (a : ℂ) (F : Series (Fin n))

def choose (c : Fin n → ℂ) : Series (Fin n) →L[ℝ] ℂ :=
  collect key (fun U => ∏ i ∈ univ \ U, c i)

lemma respects (c : Fin n → ℂ) : Respects (choose c) := collect_scale _ _

theorem recovered (c d : Fin n → ℂ) :
    choose c (exp (∑ i, letter i (d i))) = ∏ i, (d i + c i) := by
  rw [choose,collect_eval,Finset.prod_add,show (univ : Finset (Fin n)).powerset = univ by
    ext u; simp]
  apply sum_congr rfl
  intro U _
  rw [linear,if_pos (subset_univ _),mul_comm]

theorem bound {c : Fin n → ℂ} (h : disk c) : ‖choose c F‖ ≤ ‖F‖ := by
  rw [choose,collect_eval]
  refine (norm_sum_le _ _).trans ?_
  have p := AbsoluteSeries.selection F (univ.image key)
  rw [sum_image key_unique.injOn] at p
  refine le_trans (sum_le_sum fun U _ => ?_) p
  rw [norm_mul,norm_prod]
  exact mul_le_of_le_one_left (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
    (fun i _ => h i))

#print axioms respects
#print axioms recovered
#print axioms bound
end Square
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

