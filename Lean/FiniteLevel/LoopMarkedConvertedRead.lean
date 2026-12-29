import LoopMarkedConverted

/-!
# Exact readback after the nonlinear low chart conversion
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
variable {T₀ : Fields M} (cvt : ConversionAt Angular.test (t/2) T₀)
    (u₀ : ImplicitRows.Rows (rawMark l M) (rawMark l M) hγ 1 (front T₀))


include disk₀ u₀ cvt hv B

lemma converted_at (y : Slot l M → ℝ) (hy : Propagation.Box y) :
    rowAt (converted T₀ V ρ) y (rc v) =
      rowAt (kickRow V ρ) y (rc (enter t v)) := by
  have h := unit_box (hv.trans disk₀.room.le)
  have d := disk₀.real v hv
  have f : (0:ℝ) * (1/l.val) ≤ γ * (1/l.val) :=
    mul_le_mul_of_nonneg_right hγ (by positivity)
  rw [zero_mul] at f
  have m (u : AngleSlot M → ℝ) : TwoFields.combined y (rc u) = rc (Sum.elim y u) := by
    funext z
    cases z <;> rfl
  funext i
  rw [rowAt,rowAt,m,m,converted,kickRow]
  split
  · have g (u : AngleSlot M → ℝ) (hu : Propagation.Box u) :
        disk (rc (Sum.elim y u)) := by
      intro j
      simpa [rc] using Moving.both u y hu hy j
    rw [ev_eq _ (g _ h),ev_eq _ (g _ d),map_zero,map_zero]
  rename_i e
  let j : Slot l M := (⟨i.1,e⟩,i.2)
  have l₀ := Moving.read_gaussian hγ v y j le_rfl f T₀ V u₀ cvt h hy d
    (HighForm.root B.symm) (disk₀.exact_root v hv d B) (z:=ρ)
  have k₀ := kick_read (z:=ρ) (enter t v) y d hy j (HighForm.root B.symm)
    (disk₀.exact_root v hv d B)
  exact l₀.trans k₀.symm

theorem converted_readback (s : Scale l m H) (X : Modes l M)
    (v₀ : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1) :
    rowAt (converted T₀ V ρ) (highArgument (scaleHigh s) ε X) (rc v) =
      rc (kickPoint B s ρ ε X) := by
  rw [converted_at disk₀ hv B cvt u₀ _ v₀,kick_readback disk₀ hv B s X v₀]

#print axioms converted_at
#print axioms converted_readback
end YMCS.Torus.WilsonLoop.Marked.Ball
