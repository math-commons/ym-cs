import LoopMarkedSelect
/-!
# Recover the product of matrix entries from the bare Wilson source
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
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {N : Shape} (C : Fin n → Chart N t b) (a c : Fin n → Color)
    (hb₁ : b ≤ 1) {v : AngleSlot N → ℝ} (hv : ‖v‖ ≤ b)

def offset (a c : Fin n → Color) : Fin n → ℂ :=
  fun i => (1:Block) (a i) (c i)

def line (a c : Fin n → Color) : Series (Fin n) →L[ℝ] ℂ :=
  Square.choose (offset a c)

lemma line_respects : Respects (line a c) := Square.respects _

lemma line_bound (R : Series (Fin n)) : ‖line a c R‖ ≤ ‖R‖ := by
  apply Square.bound
  intro i
  rw [offset,Matrix.one_apply]
  split <;> simp

include hb₁ hv in
lemma bare_linear : frozen (rc v) (bundle C a c 0 0) =
    ∑ i, Square.letter i (values C a c i (expPoint t v)) := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with z hz
  have g := rc_unit hz
  have f := rc_unit (unit_box (hv.trans hb₁))
  have k : disk (Sum.elim (rc v) (rc z)) := by
    rintro (i|i)
    · exact f i
    exact g i
  change ev (rc z) _ = ev (rc z) _
  rw [freeze_ev _ f _ _ g,bundle,live,add_zero,add_zero,ev_eq _ k,ev_eq _ g,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  exact (represented C a c hb₁ v hv _ g i).trans
    (by rw [Square.letter,read_atom,Occurrence.point])

include hb₁ hv in
theorem recovery :
    line a c (seriesAt (bundle C a c 0 0) (rc v)) =
      ∏ i, ((C i).value (expPoint t v)).val (a i) (c i) := by
  rw [seriesAt,bare_linear C a c hb₁ hv,line,Square.recovered]
  simp [values,Chart.entryValue,offset]

#print axioms line_respects
#print axioms line_bound
#print axioms bare_linear
#print axioms recovery
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

