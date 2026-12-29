import LoopMarkedRun
/-!
# Isolate the central series of all monomials containing a prescribed tag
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
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
variable {N N' : Shape} {S : AngleSlot N' → Series (AngleSlot N)}
    (stage : Stage N N' t b S)
    {R : Series (Var N' n)} {Z : Series (Var N n)}
    (z : SingleChart t) (ht : 0 < t)

def incident (K : Series (Var N n)) (i : Fin n) := frozen 0 (touch (labels N i) K)

lemma frozen_zero (N : Shape) (n : ℕ) : frozen 0 (0 : Series (Var N n)) = 0 := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with x hx
  have k := rc_unit hx
  have u : disk (Sum.elim (0 : AngleSlot N → ℂ) (rc x)) := by
    rintro (j|j); simp; exact k _
  change ev (rc x) _ = ev (rc x) _
  rw [freeze_ev _ (by intro; simp) _ _ k,
    ev_eq _ u,map_zero,ev_eq _ k,map_zero]

lemma incident_zero (N : Shape) (i : Fin n) : incident (0 : Series (Var N n)) i = 0 := by
  rw [incident,touch,cut_blank,sub_zero,frozen_zero]

lemma frozen_sub (A B : Series (Var N n)) :
    frozen 0 (A-B) = frozen 0 A - frozen 0 B := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with x hx
  have k := rc_unit hx
  have u : disk (Sum.elim (0 : AngleSlot N → ℂ) (rc x)) := by
    rintro (j|j); simp; exact k _
  change ev (rc x) _ = ev (rc x) _
  have h := freeze_ev (0 : AngleSlot N → ℂ) (by intro; simp) (U:=Fin n)
  rw [h _ _ k,ev_eq _ k,map_sub,← ev_eq _ k,← ev_eq _ k,h _ _ k,h _ _ k,ev_eq _ u,map_sub]
  rfl

lemma touch_plus (A B : Series J) (F : Set J) :
    touch F (A+B) = touch F A + touch F B := by
  unfold touch
  rw [cut_add]
  abel

include stage hb z ht in
theorem roll (K : Series (Var N' n)) (Z : Series (Var N n)) (i : Fin n) :
    incident (credit S K Z) i = incident K i + incident (deposit Z) i := by
  rw [incident,credit,touch_plus,static_touch stage.row]
  apply YMCS.Degrees.germ_ext
  filter_upwards with x hx
  have k := rc_unit hx
  have u : disk (Sum.elim (0 : AngleSlot N → ℂ) (rc x)) := by
    rintro (j|j); simp; exact k _
  change ev (rc x) _ = ev (rc x) _
  rw [freeze_ev _ (by intro; simp) _ _ k,ev_eq _ u,map_add,← ev_eq _ u,
    static_read stage.row u,ev_eq _ k,map_add,← ev_eq _ k,← ev_eq _ k,
    incident,incident,freeze_ev _ (by intro; simp) _ _ k,freeze_ev _ (by intro; simp) _ _ k]
  have m : transport S (Sum.elim (0 : AngleSlot N → ℂ) (rc x)) = Sum.elim (0 : AngleSlot N' → ℂ) (rc x) := by
    funext j
    cases j with
    | inl j => exact Stage.at_zero hb stage z ht _
    | inr j => rfl
  rw [m]
  rfl

#print axioms frozen_zero
#print axioms incident_zero
#print axioms frozen_sub
#print axioms roll
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
