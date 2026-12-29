import LoopMarkedSwitched
import LoopMarkedFed

/-!
# Reading the two angular inputs at the very same joint source point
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

variable (y : Slot l M → ℝ) (Y₁ : Row (fine l M))
    (hy : Propagation.Box y) (hv₁ : ‖v‖ < 1) (hy₁ : rowAt L y (rc v) = rc Y₁)


def twistAngle (s : Scale l m H) (P₀ : Potential l M) (D₀ : AnglesAt l M)
    (t ρ : ℝ) (v : Row M) (Y₁ : Row (fine l M)) (e₀ : Edge l M) :=
  Angular.angle (wall (Chart.triple (above P₀ t v e₀) (below D₀ t v e₀) (rise s ρ Y₁ e₀)))

include hy hv₁ in
lemma mixed_disk : disk (TwoFields.combined y (rc v)) := by
  rintro (j|j)
  · simpa [TwoFields.combined] using hy j
  simpa [TwoFields.combined,rc] using unit_box hv₁.le j

include f₀ hv₁ in
lemma feed_off (s : Scale l m H) (ρ : ℝ)
    (e₀ : Edge l M) (i : Smoothing.Index) :
    ev (TwoFields.combined y (rc v)) (feedRows s P₀ D₀ t ρ 0 e₀ i) =
      ((Chart.triple (above P₀ t v e₀) (below D₀ t v e₀) 0 i : ℝ) : ℂ) := by
  have h : rowAt (0:JointLift l M) y (rc v) = rc 0 := by
    funext j
    rw [rowAt,Pi.zero_apply,ev]
    simp [show ∀ n, AbsoluteSeries.entry n (0:mixed l M) = 0 from
      fun n => map_zero (projection n),rc]
  have g : rise s ρ (0:Row (fine l M)) e₀ = 0 := by ext; simp [rise]
  rw [feed_read f₀ s ρ v y hv₁ e₀ _ h,g]

include d₀ f₀ w₀ v₀ hy hv₁ hy₁ in
lemma twist_read (e₀ : Edge l M) :
    let α := twistAngle s P₀ D₀ t ρ v Y₁ e₀
    let D := Angular.put (below D₀ t v e₀)
    let g := fixedGauge P₀ t v e₀.1
    Angular.put α = g * Angular.put (rise s ρ Y₁ e₀) * g⁻¹ * D ∧
      ∀ i, ev (TwoFields.combined y (rc v)) (correction t a A₁
        (feedRows s P₀ D₀ t ρ L e₀) (feedRows s P₀ D₀ t ρ 0 e₀) i) =
        (((t/2)⁻¹ * (α i - below D₀ t v e₀ i) : ℝ) : ℂ) := by
  exact correction_read (angleRate l hσ) e₀.1 _ (mixed_disk y hy hv₁) w₀
    (TwoFields.mark (TwoFields.corners l M)) (v₀.on hσ d₀ e₀) (v₀.off hσ e₀)
    _ _ _ (feed_read f₀ s ρ v y hv₁ e₀ _ hy₁) (feed_off f₀ y hv₁ s ρ e₀) t

#print axioms mixed_disk
#print axioms feed_off
#print axioms twist_read
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
