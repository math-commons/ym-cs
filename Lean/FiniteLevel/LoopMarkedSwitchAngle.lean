import LoopMarkedSwitchRead

/-!
# The accepted displacement rows read the prescribed rotations, before any trace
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


def fullAngle (s : Scale l m H) (P₀ : Potential l M) (D₀ : AnglesAt l M)
    (t ρ : ℝ) (v : Row M) (Y₁ : Row (fine l M)) : Row (fine l M) :=
  fun j => (t/2)⁻¹ * twistAngle s P₀ D₀ t ρ v Y₁ j.1 j.2

include d₀ f₀ w₀ v₀ hy hv₁ hy₁

theorem read_angular :
    rowAt (switchedRows s P₀ D₀ t ρ a L A₁) y (rc v) =
      rc (fullAngle s P₀ D₀ t ρ v Y₁) := by
  funext j
  have k := (twist_read hσ d₀ f₀ w₀ v₀ y Y₁ hy hv₁ hy₁ j.1).2 j.2
  have u (D R : mixed l M) :
      ev (TwoFields.combined y (rc v)) (D+R) =
      ev (TwoFields.combined y (rc v)) D + ev (TwoFields.combined y (rc v)) R := by
    have m := mixed_disk y hy hv₁
    rw [ev_eq _ m,ev_eq _ m,ev_eq _ m,map_add]
  rw [rowAt,switchedRows,u,k,raise_eval _ _ _ (unit_box hv₁.le),stationary_real f₀ v hv₁,
    rc,fullAngle,below]
  rw [← Complex.ofReal_add]
  congr 1
  have h := half_pos v₀.pos
  rw [mul_sub,inv_mul_cancel_left₀ h.ne']
  ring

theorem read_link (e₀ : Edge l M) :
    let g := fixedGauge P₀ t v e₀.1
    expPoint t (fullAngle s P₀ D₀ t ρ v Y₁) e₀ =
      g * expPoint (rawRadius s ρ) Y₁ e₀ * g⁻¹ * expPoint t (realRead D₀ v) e₀ := by
  have h := (twist_read hσ d₀ f₀ w₀ v₀ y Y₁ hy hv₁ hy₁ e₀).1
  have k : (t/2) • assemble (fine l M) (fullAngle s P₀ D₀ t ρ v Y₁) e₀ =
      twistAngle s P₀ D₀ t ρ v Y₁ e₀ :=
    smul_inv_smul₀ (half_pos v₀.pos).ne' _
  have p : Angular.put (rise s ρ Y₁ e₀) = expPoint (rawRadius s ρ) Y₁ e₀ := by
    change Angular.put _ =
      Angular.put ((2*(scaleHigh s/ρ)/2) • assemble (fine l M) Y₁ e₀)
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    rfl
  change Angular.put ((t/2) • assemble (fine l M) (fullAngle s P₀ D₀ t ρ v Y₁) e₀) = _
  rw [k,← p]
  exact h

#print axioms read_angular
#print axioms read_link
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
