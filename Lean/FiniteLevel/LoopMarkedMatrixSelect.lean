import LoopMarkedMatrixDifferentiable
/-!
# Selecting the entire high tangent from a real read and local conjugation covariance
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
namespace Chart
variable (C : Chart (fine l M) t b)
def derivative : Modes l M →ₗ[ℝ] Block where
  toFun X := Matrix.of fun i j => fderiv ℝ
    (fun Y => (C.value (displaced W ε Y)).val i j) 0 X
  map_add' X Y := by ext; simp
  map_smul' a X := by ext; simp

lemma high_origin : C.value (displaced W ε 0) = 1 := by
  rw [show displaced W ε 0 = 1 by
    funext j
    rw [link_value,map_zero,smul_zero,Colour.move_zero]
    rfl]
  exact C.one

include src row hb

theorem linear : LinearReading (fun X => C.value (displaced W ε X))
    (C.derivative (ε:=ε) W) := by
  intro X
  refine ⟨by simp only [zero_smul,C.high_origin]; rfl,fun i j => ?_⟩
  have h := deriv_field src row hb W (C.entry_read i j)
  let f := fun Y => (C.value (displaced W ε Y)).val i j
  have e : f = fun Y => C.entryValue i j (displaced W ε Y) + (1:Block) i j := by
    funext Y
    rw [entryValue,sub_add_cancel]
  have d : DifferentiableAt ℝ f 0 := by
    rw [e]
    exact h.add_const _
  have g : HasDerivAt (fun z : ℝ => z • X) X 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const X
  have u : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • X) := by
    rw [zero_smul]
    exact d.hasFDerivAt
  exact u.comp_hasDerivAt 0 g

theorem selects
    (k : Covariant (δ/ε) (fun X => (C.value (displaced W ε X)).val))
    (rot : RadialRotation (fun X => C.value (displaced W ε X))) :
    ∃ U : Model l M ε δ, Fits W C U := by
  obtain ⟨U,_,g⟩ := C.chosen src row hb W k
    (has_row (C.linear src row hb W) rot (physical_disc src.source).1)
  exact ⟨U,g⟩

#print axioms derivative
#print axioms high_origin
#print axioms linear
#print axioms selects
end Chart
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
