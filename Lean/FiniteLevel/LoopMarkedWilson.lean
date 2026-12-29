import LoopMarkedPieces
/-!
# Exact marked and unmarked cut propagation of a fundamental Wilson loop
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
variable {R K T : Series (Var (fine l M) n)} {Z Y : Series (Var M n)}
    (C : Fin n → Chart (fine l M) t b) (a c : Fin n → Color)
variable {s₀ : Scale l m H}
  {R₀ K₀ : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Vacuum.Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R₀ K₀ t b ε δ E₀ E W₀)
  {G₁ : Field (fine l M) → ℂ} {F : Series (Fin n) →L[ℝ] ℂ}
namespace ColourPath
variable {N : Shape}

def mark (C : Contour N) (G : Field N → ℂ) (Y : Field N) := G Y * C.value Y

theorem starts (C : Contour N) {G : Field N → ℂ} (adm : Slice.Admitted G)
    (hb₁ : b ≤ 1) : RepresentsDensity t b G (mark C G) close (load (cells t b C)) := by
  have e : Slice.Admitted (mark C G) := by
    have u := adm.meas.mul C.continuous.measurable
    refine ⟨u,adm.int.norm.mono' u.aestronglyMeasurable ?_,?_⟩
    · exact Eventually.of_forall fun Y => (norm_mul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (C.bound Y))
    intro g X
    rw [mark,mark,C.gauge,adm.inv]
  refine ⟨adm,e,fun v hv => ?_⟩
  rw [opened _ hb₁ hv,cells_loop]
  rfl

include src row mv in
theorem start_cut (C : Contour (fine l M)) (adm : Slice.Admitted G)
    (h : 0 ≤ heat τ ε) {Y : Path C.word.length → Series (Var M C.word.length)}
    (j : ∀ η, Push s E t b ε δ G L (load (cells t b C) η) (Y η)) :
    RepresentsDensity t b (W₀.cut.applyK (heat τ ε) G)
      (W₀.cut.applyK (heat τ ε) (mark C G)) close Y ∧
    ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
      W₀.cut.applyK (heat τ ε) G (expPoint t v) ≠ 0 :=
  RepresentsDensity.advance src row mv j close_respects (starts C adm row.room.le) h

#print axioms starts
#print axioms start_cut
end ColourPath
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

