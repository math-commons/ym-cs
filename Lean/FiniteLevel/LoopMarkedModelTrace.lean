import LoopMarkedModelProduct
/-!
# Matrix and trace tangents on an interpolated slot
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
namespace Model
open scoped Matrix.Norms.Operator
variable (U : Model l M ε δ)

def matrix (X : Modes l M) := (U.U X).val - 1
def cell (a c : Color) (X : Modes l M) := U.matrix X a c
def trace (X : Modes l M) := (U.U X).val.trace / 2 - 1
def tangent (X : Modes l M) := Colour.lie (ε • U.p X)
def coefficient (X : Modes l M) := -(U.tangent X).det / 2
def meanLead := -((ε^2 * factor (δ/ε) * (3*pairing U.p U.p) : ℝ) : ℂ) / 2
def fullLead (a c : Color) : ℂ :=
  if a = c then -((ε^2 * (3*pairing U.p U.p) : ℝ) : ℂ) / 2 else 0

lemma cell_cont (a c : Color) : Continuous (U.cell a c) :=
  (U.cont.subtype_val.matrix_elem a c).sub continuous_const

lemma trace_cont : Continuous U.trace :=
  (U.cont.subtype_val.matrix_trace.div_const _).sub continuous_const

lemma cell_bound (a c : Color) (X : Modes l M) : ‖U.cell a c X‖ ≤ 2 := by
  have h : ‖(1:Block) a c‖ ≤ 1 := by rw [Matrix.one_apply]; split <;> simp
  rw [cell,matrix,Matrix.sub_apply]
  exact (norm_sub_le _ _).trans ((add_le_add (entry_le (U.U X).property _ _) h).trans
    (by norm_num))

lemma trace_bound (X : Modes l M) : ‖U.trace X‖ ≤ 2 := by
  have v : ‖(U.U X).val.trace / 2‖ ≤ 1 := by
    rw [norm_div,Matrix.trace_fin_two,Complex.norm_ofNat,
      div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (norm_add_le _ _).trans ?_
    linarith only [entry_le (U.U X).property 0 0,entry_le (U.U X).property 1 1]
  exact (norm_sub_le _ _).trans ((add_le_add v norm_one.le).trans (by norm_num))

lemma first (a c : Color) (X : Modes l M) :
    Tendsto (fun z : ℝ => U.cell a c (z • X) / (z:ℂ))
      (𝓝[≠] 0) (𝓝 (U.tangent X a c)) := by
  obtain ⟨h,k⟩ := U.linear.jet X
  refine (k a c).tendsto_slope_zero.congr' (Eventually.of_forall fun z => ?_)
  simp only [zero_add,h,Complex.real_smul,Complex.ofReal_inv,cell,matrix,Matrix.sub_apply]
  ring

lemma second (X : Modes l M) :
    Tendsto (fun z : ℝ => U.trace (z • X) / (z:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (U.coefficient X)) :=
  Ray.second (g:=fun z => U.U (z • X)) (U.linear.jet X)

lemma trace_main (h : 0 < δ/ε) : partition (δ/ε) U.coefficient = U.meanLead := by
  unfold partition coefficient tangent meanLead
  rw [← determinant _ U.linear.turns h,integral_div,integral_neg]
  rfl

lemma mean_scale (a c : Color) :
    (if a = c then U.meanLead else 0) = (factor (δ/ε):ℂ) * U.fullLead a c := by
  unfold fullLead
  split
  · unfold meanLead
    push_cast
    ring
  rw [mul_zero]

#print axioms cell_cont
#print axioms trace_cont
#print axioms cell_bound
#print axioms trace_bound
#print axioms first
#print axioms second
#print axioms trace_main
#print axioms mean_scale
end Model
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
