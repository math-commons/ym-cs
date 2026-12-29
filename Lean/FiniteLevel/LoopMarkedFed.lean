import LoopMarkedWindow

/-!
# Reading the three parts in their actual physical normalization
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


def above (P₀ : Potential l M) (t : ℝ) (v : Row M) (e₀ : Edge l M) :=
  Chart.level P₀ e₀.1 ((t/2) • v)

def below (D₀ : AnglesAt l M) (t : ℝ) (v : Row M) (e₀ : Edge l M) : Angular.R :=
  fun i => (t/2) * realRead D₀ v (e₀,i)

def rise (s : Scale l m H) (ρ : ℝ) (Y₁ : Row (fine l M)) (e₀ : Edge l M) : Angular.R :=
  fun i => (scaleHigh s/ρ) * Y₁ (e₀,i)

lemma feed_gauge (P₀ : Potential l M) (t : ℝ) (v : Row M) (y : Slot l M → ℝ)
    (hv₁ : Propagation.Box v) (e₀ : Edge l M) (i : Axis) :
    ev (TwoFields.combined y (rc v)) (raised l ((t/2) • asSeries M (P₀ e₀.1 i))) =
      (above P₀ t v e₀ i : ℂ) := by
  rw [raise_eval _ _ _ hv₁,eval_eq _ _ hv₁,map_smul,← eval_eq,linear_read _ v hv₁,
    above,Chart.level,pairing_scale,Complex.real_smul,Complex.ofReal_mul]

include f₀ in
lemma feed_center (v : Row M) (y : Slot l M → ℝ)
    (hv₁ : ‖v‖ < 1) (e₀ : Edge l M) (i : Axis) :
    ev (TwoFields.combined y (rc v)) (raised l ((t/2) • D₀ (e₀,i))) =
      (below D₀ t v e₀ i : ℂ) := by
  have h := unit_box hv₁.le
  rw [raise_eval _ _ _ h,eval_eq _ _ h,map_smul,← eval_eq,stationary_real f₀ v hv₁,
    below,Complex.real_smul,Complex.ofReal_mul]

include f₀ in
lemma feed_read (s : Scale l m H) (ρ : ℝ) (v : Row M) (y : Slot l M → ℝ)
    (hv₁ : ‖v‖ < 1) (e₀ : Edge l M) (Y₁ : Row (fine l M))
    (hy₁ : rowAt L y (rc v) = rc Y₁) (i : Smoothing.Index) :
    ev (TwoFields.combined y (rc v)) (feedRows s P₀ D₀ t ρ L e₀ i) =
      ((Chart.triple (above P₀ t v e₀) (below D₀ t v e₀) (rise s ρ Y₁ e₀) i : ℝ) : ℂ) := by
  rw [feedRows,Chart.triple,Chart.triple]
  split
  · exact feed_gauge P₀ t v y (unit_box hv₁.le) e₀ i.2
  split
  · exact feed_center f₀ v y hv₁ e₀ i.2
  rw [ev_real,rise,Complex.ofReal_mul]
  exact congrArg ((↑(scaleHigh s/ρ):ℂ) * ·) (congrFun hy₁ (e₀,i.2))

#print axioms feed_gauge
#print axioms feed_center
#print axioms feed_read
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
