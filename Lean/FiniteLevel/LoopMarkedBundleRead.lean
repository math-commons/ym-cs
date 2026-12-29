import LoopMarkedBundleWhole
/-!
# The recurrence reads the same normalized analytic function at every angular field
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
open ScoreRows.Propagation
variable (v : AngleSlot M → ℝ) (hv : ‖v‖ ≤ b)
include row hv in
theorem transport_at (x : Fin n → ℂ) :
    transport D (Sum.elim (rc v) x) = Sum.elim (angleAt L v s ε 0) x := by
  have u := unit_box (hv.trans row.room.le)
  have z : highArgument (scaleHigh s) ε (0:Modes l M) = 0 := by ext; simp [highArgument]
  funext j
  cases j with
  | inr i => rfl
  | inl i =>
    have d := still_value (L i) 0 (rc v) (by intro; simp) (rc_unit u)
    rw [row.fixed] at d
    change ev (TwoFields.combined 0 (rc v)) (raised l (D i)) =
      ev (TwoFields.combined 0 (rc v)) (L i) at d
    rw [raise_eval _ _ _ u,YMCS.SeriesGradient.eval_eq _ _ u] at d
    change ev (rc v) (D i) = angleAt L v s ε 0 i
    rw [angleAt,z]
    exact d

include src row hv in
theorem static_fiber (T₁ : CoreForm E t v)
    (R : Series (Var (fine l M) n)) (Z : Series (Var M n)) :
    seriesAt (Z + subst R (static n D)) (rc v) = Marked.packed L R Z v s ε := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with u hu
  have g := rc_unit hu
  have f := rc_unit (unit_box (hv.trans row.room.le))
  have h := angular_unit L v T₁ row.reads hv 0 (Gibbs.origin _ (radius_positive src).le)
  have k := (current v T₁ L _ g row.reads hv).unit
  change ev (rc u) _ = ev (rc u) _
  rw [Marked.packed,ev_eq _ g _,show ∀ X Y : Series (Fin n),
    ev (rc u) (X * Y) = ev (rc u) X * ev (rc u) Y from
      fun _ _ => map_mul (evaluate (character _ g)) _ _]
  change ev (rc u) _ = _
  rw [series_ev _ f g,series_ev _ f g,series_ev _ h g,← Complex.exp_add,
    show ev (Sum.elim (rc v) (rc u)) (Z + subst R (static n D)) =
      ev (Sum.elim (rc v) (rc u)) Z + ev (Sum.elim (rc v) (rc u)) (subst R (static n D))
      from map_add (evaluate (character _ k)) _ _,
    static_read (stable_price row) (show disk (Sum.elim (rc v) (rc u)) from k),transport_at row v hv]

#print axioms transport_at
#print axioms static_fiber
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

