import LoopMarkedModel
/-!
# Row and covariance arithmetic for deterministic connector changes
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

variable (U V : Model l M ε δ)

def mul : Model l M ε δ where
  U := fun X => U.U X * V.U X
  p := U.p + V.p
  cont := U.cont.mul V.cont
  linear := U.linear.mul V.linear
  turns := by
    intro g a X h
    have u : (U.U (act g X)).val = _ := U.turns g a X h
    have v : (V.U (act g X)).val = _ := V.turns g a X h
    change (U.U (act g X)).val * (V.U (act g X)).val =
      g.val * ((U.U X).val * (V.U X).val) * (g⁻¹).val
    rw [u,v]
    simp only [mul_assoc]
    rw [← mul_assoc (g⁻¹).val g.val,show (g⁻¹).val * g.val = 1 by
      simpa using YMCS.Torus.mul_inv (g⁻¹),one_mul]

def unit (l : ℕ+) (M : Shape) (ε δ : ℝ) : Model l M ε δ where
  U := fun _ => 1
  p := 0
  cont := continuous_const
  linear := initial
  turns := by
    intro g _ _ _
    change (1:Block) = g.val * 1 * (g⁻¹).val
    rw [mul_one,YMCS.Torus.mul_inv]

def inv : Model l M ε δ where
  U := fun X => (U.U X)⁻¹
  p := -U.p
  cont := U.cont.inv
  linear := U.linear.inv
  turns := by
    intro g a X h
    have p : U.U (act g X) = g * U.U X * g⁻¹ := Subtype.ext (U.turns g a X h)
    change ((U.U (act g X))⁻¹).val = _
    rw [p,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
    rfl

theorem base : U.U 0 = 1 := by
  apply Subtype.ext
  simpa using (U.linear.jet 0).1

#print axioms mul
#print axioms unit
#print axioms inv
#print axioms base
end Model
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
