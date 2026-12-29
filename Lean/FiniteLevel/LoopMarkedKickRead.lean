import LoopMarkedKickRows
import LoopMarkedShock

/-!
# Physical readback of the original displacement at every real low angle
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {γ L₀ : ℝ} {hγ : 0 ≤ γ} {V : SeriesMat l M}

open YMCS.RowSubstitution
variable (disk₀ : RootDisk E t b hγ L₀ V) {ρ : ℝ} (hp : 0 < ρ)
    (room : ρ * L₀ ≤ 1) (a : 2*σ ≤ γ)
    {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b) (B : CoreForm E t v)
    {J : Type} (p : J → Point (fine l M) 1)


include disk₀ hv in
theorem kick_readback (s : Scale l m H) (X : Modes l M)
    (v₀ : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1) :
    rowAt (kickRow V ρ) (highArgument (scaleHigh s) ε X) (rc (enter t v)) =
      rc (kickPoint B s ρ ε X) := by
  let y := highArgument (scaleHigh s) ε X
  have d := disk₀.real v hv
  have m : TwoFields.combined y (rc (enter t v)) = rc (glue (enter t v) y) := by
    funext z
    cases z <;> rfl
  funext i
  change _ = ((kickPoint B s ρ ε X i : ℝ) : ℂ)
  rw [rowAt,kickRow,kickPoint,velocity,m]
  split
  · have hp₁ : disk (rc (glue (enter t v) y)) := by
      intro j
      simpa [rc] using glue_box (enter t v) y d v₀ j
    simp [ev_eq _ hp₁]
  rename_i e
  let j : Slot l M := (⟨i.1,e⟩,i.2)
  have h := kick_read (z:=ρ) (enter t v) y d v₀ j (HighForm.root B.symm)
    (disk₀.exact_root v hv d B)
  refine h.trans ?_
  change (↑((injection (HighForm.root B.symm) ρ y) j.1 j.2) : ℂ) = ↑(_ : ℝ)
  have h₁ : injection (HighForm.root B.symm) ρ y =
      (ρ/scaleHigh s) • Slice.offset B ε X := by
    rw [← high_offset B (positive_high s) ε X]
    unfold injection y
    rw [smul_smul,div_mul_cancel₀ _ (positive_high s).ne']
  rw [h₁]
  simp [blockRow,Slice.offset,j]
  ring

#print axioms kick_readback
end YMCS.Torus.WilsonLoop.Marked.Ball
