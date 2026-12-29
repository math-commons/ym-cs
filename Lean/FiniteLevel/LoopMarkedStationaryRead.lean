import LoopMarkedStationary
/-!
# The low rows give the physical center in the prescribed gauge at every admissible angle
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
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion

def stationary (E : Vacuum.Branch l M β τ A) (P : Smoothing.MatrixData.Potential l M)
    (t : ℝ) (u : AngleSlot M → ℝ) :=
  rotate (fixedGauge P t u) (E.center (expPoint t u))

lemma still_at {u : AngleSlot M → ℝ} (B : CoreForm E t u) (ε : ℝ) :
    displaced B ε 0 = E.center (expPoint t u) := by
  rw [displaced,Slice.offset_zero,show (0:Space2 l M).ofLp = 0 from rfl,Slice.still]

lemma stationary_zero (P : Smoothing.MatrixData.Potential l M) :
    stationary E P t 0 = 1 := by
  rw [stationary,gauge_zero,exp_zero,center_one]
  funext e
  simp [rotate]

include src row in
theorem stationary_read {u : AngleSlot M → ℝ} (hu : ‖u‖ ≤ b) (B : CoreForm E t u) :
    ∃ y : AngleSlot (fine l M) → ℝ, ‖y‖ ≤ b ∧
      expPoint t y = stationary E P t u ∧ ∀ i, ev (rc u) (D i) = rc y i := by
  obtain ⟨_,y,g,e,f⟩ := row.actual u hu B 0 (zero_mem l M (radius_positive src))
  rw [still_at] at e
  refine ⟨y,g,e,?_⟩
  have z := unit_box (hu.trans row.room.le)
  have a := high_unit src.source 0 (zero_mem l M (radius_positive src))
  have v : Box (physicalRow s ε 0 u) := by
    rintro (i|i)
    · exact a i
    exact z i
  have k : highArgument (scaleHigh s) ε (0:Modes l M) = 0 := by ext; simp [highArgument]
  have eq : rc (physicalRow s ε 0 u) = TwoFields.combined 0 (rc u) := by
    rw [physicalRow,k]
    funext j
    cases j <;> rfl
  intro i
  have w := f v i
  change ev (rc (physicalRow s ε 0 u)) (L i) = _ at w
  rw [eq] at w
  have d := still_value (L i) 0 (rc u) (by intro; simp) (rc_unit z)
  rw [row.fixed] at d
  change ev (TwoFields.combined 0 (rc u)) (raised l (D i)) =
    ev (TwoFields.combined 0 (rc u)) (L i) at d
  rw [raise_eval _ _ _ z,YMCS.SeriesGradient.eval_eq _ _ z] at d
  exact d.trans w

#print axioms still_at
#print axioms stationary_zero
#print axioms stationary_read
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
