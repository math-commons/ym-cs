import LoopMarkedRecordedScale
import AngleLimit

/-!
# Identifying the deterministic representative with its exact site rotations on the germ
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


def fixedGauge (P₀ : Potential l M) (t : ℝ) (u : Row M) : Frames (fine l M) :=
  fun x => ScoreRows.link (Chart.level P₀ x ((t/2) • u))

lemma gauge_zero (P₀ : Potential l M) (t : ℝ) :
    fixedGauge P₀ t 0 = fun _ => 1 := by
  funext x
  have z : Chart.level P₀ x 0 = 0 := by
    funext i
    simp [Chart.level,MatrixData.pairing]
  rw [fixedGauge,smul_zero,z,link_regular.2.1]

lemma explicit_orbit (E₀ : Branch l M β τ A₀) (P₀ : Potential l M) :
    ∀ᶠ u in 𝓝 (0:Row M),
      linksOf (assemble (fine l M) (Chart.out E₀ P₀ u)) =
        rotate (fun x => ScoreRows.link (Chart.level P₀ x u))
          (E₀.center (linksOf (assemble M u))) := by
  have y : ∀ᶠ u in 𝓝 (0 : Row M), ∀ e, Angular.put (Chart.turn (args E₀ P₀ e u)) =
      Assembly.Smoothing.product (args E₀ P₀ e u) :=
    eventually_all.mpr fun e =>
      (Assembly.Smoothing.near.comp (args_limit E₀ P₀ e)).eventually Angular.angle_put
  filter_upwards [exp_feed M,feed_limit.eventually (selected_point E₀),y] with u h d z
  rw [← h,← d]
  funext e
  exact z e

include f₀ in
theorem explicit_germ (p₀ : 0 < t) :
    ∀ᶠ u in 𝓝 (0 : Row M),
      expPoint t (realRead D₀ u) =
        rotate (fixedGauge P₀ t u) (E₀.center (expPoint t u)) := by
  have a₁ : Tendsto (fun u : Row M => (t/2) • u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=t/2)).smul (tendsto_id (x:=𝓝 (0:Row M)))
  filter_upwards [f₀.read,a₁.eventually (explicit_orbit E₀ P₀)] with u h₁ y
  rw [expPoint,expPoint,atField,atField,h₁,map_smul,smul_inv_smul₀ (half_pos p₀).ne',
    ← map_smul]
  exact y

#print axioms gauge_zero
#print axioms explicit_orbit
#print axioms explicit_germ
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
