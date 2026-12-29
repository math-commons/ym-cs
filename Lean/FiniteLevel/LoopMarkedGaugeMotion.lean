import LoopMarkedFrozenGauge

/-!
# The rotated angular series stays inside the real box and reads the exact displaced field
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Stable
open YMCS.Triple YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Germ
open scoped ContDiff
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
variable {J : Type} {U : TwoFields.Mixed l M J} {φ ψ₀ : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

variable (R₀ : J → Prop) (x : J → ℂ) (hx : disk x) (Y : Series J)

variable {d : ℕ} {A₁ : Fin n → TwoFields.Mixed l M J}
    {v : AngleSlot M → ℝ} (B : CoreForm E t v) (hv : ‖v‖ ≤ b)
    (e : AngleSlot M ↪ J) (he : ∀ i, x (e i) = v i) (clear : ∀ i, ¬ R₀ (e i))

variable (p : J → Point (fine l M) 1) (same₀ : ∀ i, p (e i) = TwoFields.corners l M i)
    (a₀ : ∀ i, incident p A₁ q hσ i ≤ quota s / 2)
open YMCS.RowSubstitution

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {ρ : ℝ} (d₀ : Original s E t b ρ hσ L)
   (read : FieldSeries (rawRadius s ρ) 1 ψ F)

open YMCS.Descent YMCS.Descent.Chart YMCS.Descent.Stokes YMCS.Descent.First
open ScoreRows.Propagation.Assembly.Smoothing
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible.LocalLift

open Assembly.Smoothing.MatrixData
variable {P₀ : Potential l M} {D₀ : AnglesAt l M}
  (f₀ : Chart.Follows E₀ P₀ (t/2) D₀)

variable {a ξ : ℝ} {A₁ : Axis → Series Smoothing.Index}
  (w₀ : WallDisk a A₁)
variable (v₀ : StableWindow s hσ P₀ D₀ a t ρ ξ)


lemma overlaid {v : Row M} {y : Slot l M → ℝ} (hv : ‖v‖ ≤ b) (hy : ‖y‖ ≤ b) :
    ‖Sum.elim y v‖ ≤ b := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hv)).mpr
  rintro (i|i)
  · exact (norm_le_pi_norm y i).trans hy
  exact (norm_le_pi_norm v i).trans hv

lemma at_rate (L : JointLift l M)
    (u : UnitRows (TwoFields.corners l M) (rate_pos s).le
      (locate ∘ AnalyticHistory.tail) L) :
    TwoFields.accepts s (TwoFields.corners l M) L := by
  intro i
  have t₀ := u i
  unfold rateOut at t₀
  have e : 2 * (s.r/2*l.val) * (1/l.val:ℝ) = s.r := by field_simp
  refine le_trans ?_ t₀
  apply (SpatialCost.converges _ _).tsum_le_tsum _ (SpatialCost.converges _ _)
  intro n
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e.ge Metric.diam_nonneg)

include mv d₀ f₀ w₀ v₀ hb hv in
lemma motion_bound (X : Modes l M) (c : ‖highArgument (scaleHigh s) ε X‖ ≤ b) :
    ‖motionAngle s P₀ D₀ ρ ε B X‖ ≤ b := by
  let Z := switchedRows s P₀ D₀ t ρ a L A₁
  have r₀ (i) : ‖Z i‖ ≤ 1 := (boundNorm _ _).trans ((StableWindow.allows hσ d₀ w₀ v₀).unit
    _ _ _ _ i)
  have m := overlaid hv c
  have e₀ : Propagation.Box (physicalRow s ε X v) := unit_box (m.trans d₀.room.le)
  have hy := unit_box (c.trans d₀.room.le)
  have e : realRead Z (physicalRow s ε X v) = motionAngle s P₀ D₀ ρ ε B X := by
    funext i
    rw [realRead,eval_eq _ _ e₀,read_physical hσ B hv d₀ f₀ w₀ v₀ X hy]
    rfl
  rw [← e]
  exact (stays r₀ (switched_zero mv hb hσ d₀ f₀ w₀ v₀) (m.trans d₀.room.le)).trans m

#print axioms overlaid
#print axioms at_rate
#print axioms motion_bound
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
