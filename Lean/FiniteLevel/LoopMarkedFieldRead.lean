import LoopMarkedMatrix
import LoopMarkedDisplaced
/-!
# Reading field and series in the prescribed representative at the measured high variables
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
open YMCS.Marked.Analytic
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {R₀ : Series (AngleSlot (fine l M))} {φ : Field (fine l M) → ℂ}
  (h : FieldSeries t b φ R₀)

include src row hb W in
lemma actual_row (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    ∃ y : AngleSlot (fine l M) → ℝ, ‖y‖ ≤ b ∧ expPoint t y = displaced W ε X ∧
      Marked.angleAt L 0 s ε X = rc y := by
  obtain ⟨y,u,g,f⟩ := measured src row hb W X hX (0:Fin 0 → ℂ)
  refine ⟨y,u,g,?_⟩
  funext i
  have z := congrFun f (.inl i)
  rw [tagged_low] at z
  rw [Marked.angleAt,rc_zero]
  exact z

include src row hb W h

lemma observed_field (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    ev (Marked.angleAt L 0 s ε X) R₀ = φ (displaced W ε X) := by
  obtain ⟨y,u,g,f⟩ := actual_row src row hb W X hX
  rw [f,← g]
  exact h y u (unit_box (u.trans row.room.le))

theorem observed_cont : ContinuousOn (fun X => φ (displaced W ε X))
    (Gibbs.box (Free l M) (δ/ε)) := by
  have v : ‖(0:AngleSlot M → ℝ)‖ ≤ b := by simpa using hb.le
  have c := (ev_cont R₀).comp (angular_cont L 0 W row.reads v)
    (fun X hX => angular_unit L 0 W row.reads v X hX)
  exact c.congr (fun X hX => (observed_field src row hb W h X hX).symm)

theorem observed_increment (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    BoundMarks.value s ε X 0 (subst R₀ L) = φ (displaced W ε X) - φ 1 := by
  have u := lift_unit (le_refl (rateOut s)) (rate_pos s).le L row.reads
  have f := observed_field src row hb W h 0 (zero_mem l M (radius_positive src))
  have z := observed_field src row hb W h X hX
  have y : displaced W ε 0 = 1 := by
    funext j
    rw [link_value,map_zero,smul_zero,Colour.move_zero]
    rfl
  have k : highArgument (scaleHigh s) ε (0:Modes l M) = 0 := by ext; simp [highArgument]
  rw [Marked.angleAt,k,y,rc_zero] at f
  rw [Marked.angleAt,rc_zero] at z
  rw [increment_actual _ _ _ _ _ src.source u X hX 0 (by intro; simp),increment,z,f]

#print axioms actual_row
#print axioms observed_field
#print axioms observed_cont
#print axioms observed_increment
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
