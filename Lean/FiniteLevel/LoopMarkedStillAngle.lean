import LoopMarkedSwitchPhysical

/-!
# Removing the fluctuation recovers the deterministic angle exactly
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


include f₀ w₀ v₀ in
lemma still_angle (v : Row M) (hv₁ : ‖v‖ < 1) (e₀ : Edge l M) :
    twistAngle s P₀ D₀ t ρ v 0 e₀ = below D₀ t v e₀ := by
  have h := mixed_disk (l:=l) 0 (by intro; simp) hv₁
  have e : rise s ρ (0:Row (fine l M)) e₀ = 0 := by ext; simp [rise]
  obtain ⟨u,_⟩ := wall_eval (angleRate l hσ) e₀.1 _ h w₀
    (TwoFields.mark (TwoFields.corners l M)) (v₀.off hσ e₀) _ (feed_off f₀ 0 hv₁ s ρ e₀)
  have q := (w₀.back _ u).2
  rw [part1] at q
  rw [twistAngle,e,wall_frozen,q]

include d₀ f₀ w₀ v₀ hv in
lemma fixed_angle :
    motionAngle s P₀ D₀ ρ ε B 0 = realRead D₀ v := by
  have z : kickPoint B s ρ ε 0 = 0 := by ext; simp [kickPoint]
  funext i
  rw [motionAngle,z,fullAngle,still_angle hσ f₀ w₀ v₀ v (hv.trans_lt d₀.room),below,
      inv_mul_cancel_left₀ (half_pos v₀.pos).ne']

include f₀ in
lemma deterministic_zero : realRead D₀ 0 = 0 := by
  rw [f₀.read.self_of_nhds,smul_zero,Chart.out_zero,smul_zero]

include mv d₀ f₀ w₀ v₀ in
lemma still_read (v : Row M) (hv₁ : ‖v‖ ≤ b)
    (i : AngleSlot (fine l M)) :
    ev (TwoFields.combined 0 (rc v)) (switchedRows s P₀ D₀ t ρ a L A₁ i) =
      (realRead D₀ v i : ℂ) := by
  obtain ⟨B₁⟩ := mv.returns.forms v hv₁
  have u : highArgument (scaleHigh s) ε (0:Modes l M) = 0 := by ext; simp [highArgument]
  have e : Propagation.Box (highArgument (scaleHigh s) ε (0:Modes l M)) := by
    rw [u]
    intro
    simp
  have y := read_angular hσ d₀ f₀ w₀ v₀ _ _ e (hv₁.trans_lt d₀.room)
    (d₀.real v hv₁ B₁ ε 0 e)
  change rowAt _ _ _ = rc (motionAngle s P₀ D₀ ρ ε B₁ 0) at y
  rw [u,fixed_angle hσ B₁ hv₁ d₀ f₀ w₀ v₀] at y
  exact congrFun y i

#print axioms still_angle
#print axioms fixed_angle
#print axioms deterministic_zero
#print axioms still_read
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
