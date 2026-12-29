import LoopMarkedSwitchAngle

/-!
# Exact open edge holonomies in the same gauge on every physical draw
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


def motionAngle (s : Scale l m H) (P₀ : Potential l M) (D₀ : AnglesAt l M)
    (ρ ε : ℝ) (B : CoreForm E t v) (X : Modes l M) :=
  fullAngle s P₀ D₀ t ρ v (kickPoint B s ρ ε X)

def physicalRow (s : Scale l m H) (ε : ℝ) (X : Modes l M) (v : Row M) :=
  Sum.elim (highArgument (scaleHigh s) ε X) v

include d₀ f₀ w₀ v₀ hv

lemma read_physical (X : Modes l M) (hy : Propagation.Box (highArgument (scaleHigh s) ε X))
    (z : Propagation.Box (physicalRow s ε X v)) (i : AngleSlot (fine l M)) :
    evaluate (unitPoint _ z) (switchedRows s P₀ D₀ t ρ a L A₁ i) =
      ((motionAngle s P₀ D₀ ρ ε B X i : ℝ) : ℂ) := by
  have h := read_angular hσ d₀ f₀ w₀ v₀ _ _ hy (hv.trans_lt d₀.room)
    (d₀.real v hv B ε X hy)
  have y : TwoFields.combined (highArgument (scaleHigh s) ε X) (rc v) =
      rc (physicalRow s ε X v) := by
    funext j
    cases j <;> rfl
  have p := congrFun h i
  rw [rowAt,y] at p
  exact p

include mv in
theorem read_displaced (X : Modes l M)
    (hy : Propagation.Box (highArgument (scaleHigh s) ε X)) :
    expPoint t (motionAngle s P₀ D₀ ρ ε B X) =
      rotate (fixedGauge P₀ t v) (displaced B ε X) := by
  funext e₀
  have k := read_link hσ d₀ f₀ w₀ v₀ _ _ hy (hv.trans_lt d₀.room)
    (d₀.real v hv B ε X hy) e₀
  unfold motionAngle
  rw [k,kick_exp B s X d₀.radius,fixed_chart mv f₀ v hv,rotate,rotate]
  simp only [shock,Pi.mul_apply,Pi.inv_apply]
  group

#print axioms read_physical
#print axioms read_displaced
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
