import LoopMarkedParcel
/-!
# Scaling the inherited list for a single small comparison parameter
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
variable {N : Shape} (T : Series (Var N n)) (y : ℝ)
namespace Parcel

def list (T : Series (Var N n)) (y : ℝ) (i : Fin n) :=
  y⁻¹ • part T i

variable {T : Series (Var N n)} {y : ℝ} (h : Inherited T) (d : 0 < y)
include h

lemma total (y : ℝ) : ∑ i, list T y i = y⁻¹ • T := by
  simp only [list,← Finset.smul_sum,merge T h.1]

include d in
lemma restore : y • ∑ i, list T y i = T := by
  rw [total h,smul_inv_smul₀ d.ne']

lemma free (y : ℝ) : cut (tags _ _) (∑ i, list T y i) = 0 := by
  rw [total h,cut_scalar,h.1,smul_zero]

lemma hit (y : ℝ) (i : Fin n) :
    rootInput (list T y) (labels _) i = y⁻¹ • touch (labels _ i) T := by
  rw [rootInput,total h,touch,touch,cut_scalar,smul_sub]

include d in
theorem prices (W : Weight (Var N n →₀ ℕ)) (i : Fin n) {B : ℝ}
    (g : cost W (touch (labels _ i) T) ≤ y * B) :
    cost W (list T y i) ≤ B ∧ cost W (rootInput (list T y) (labels _) i) ≤ B := by
  have v : cost W (y⁻¹ • touch (labels _ i) T) ≤ B := by
    rw [scaleCost,abs_of_pos (inv_pos.mpr d),inv_mul_le_iff₀ d]
    exact g
  have w : cost W (list T y i) ≤ B := by
    rw [list,reduce,scaleCost]
    rw [scaleCost] at v
    exact (mul_le_mul_of_nonneg_left (retain_price _ _ _) (abs_nonneg _)).trans v
  rw [hit h]
  exact ⟨w,v⟩

#print axioms total
#print axioms restore
#print axioms free
#print axioms hit
#print axioms prices
end Parcel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

