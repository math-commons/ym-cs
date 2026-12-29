import LoopMarkedGaugeMotion

/-!
# Joint angle rows with both low-series identity and prescribed high-field endpoint rotations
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


structure FixedRows (s : Scale l m H) (E : Branch l M β τ A) (t b ε δ ξ : ℝ)
    (D : AnglesAt l M) (P : Potential l M) (Z : JointLift l M) : Prop where
  room : b < 1
  zero : ∀ j, AbsoluteSeries.entry 0 (Z j) = 0
  fixed : ∀ j, still (Z j) = raised l (D j)
  budget : Allows (TwoFields.corners l M) (rate_pos s).le (locate ∘ AnalyticHistory.tail) Z ξ
  actual : ∀ v : Row M, ‖v‖ ≤ b → ∀ B : CoreForm E t v,
    ∀ X ∈ Gibbs.box (Free l M) (δ/ε),
      ‖highArgument (scaleHigh s) ε X‖ ≤ b ∧
      ∃ y : Row (fine l M), ‖y‖ ≤ b ∧
        expPoint t y = rotate (fixedGauge P t v) (displaced B ε X) ∧
        ∀ z : Propagation.Box (physicalRow s ε X v), ∀ i,
          evaluate (unitPoint _ z) (Z i) = (y i : ℂ)

lemma FixedRows.reads (k : FixedRows s E t b ε δ ξ D₀ P₀ L) :
    ReadsLift s E t b ε δ L := by
  refine ⟨k.room,at_rate L (k.budget.grants _ _ _ _),?_⟩
  intro u g W₁ X h
  obtain ⟨p₁,y,w₁,r₁,e₁⟩ := k.actual u g W₁ X h
  exact ⟨p₁,y,w₁,⟨fixedGauge P₀ t u,r₁⟩,e₁⟩

variable (x₁ : Original s E t b ρ (rate_pos s).le L)
    (v₁ : StableWindow s (rate_pos s).le P₀ D₀ a t ρ ξ)
include mv src hb x₁ f₀ w₀ v₁ in
theorem fixed_rows :
    FixedRows s E t b ε δ ξ D₀ P₀ (switchedRows s P₀ D₀ t ρ a L A₁) := by
  refine ⟨x₁.room,switched_zero mv hb _ x₁ f₀ w₀ v₁,
    frozen_series mv hb _ x₁ f₀ w₀ v₁,StableWindow.allows _ x₁ w₀ v₁,?_⟩
  intro u g W₁ X h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,_⟩ := mv.data
  have u₁ := high_ball (positive_high s) (physical_disc src).1 hb c ((box_balls _).mp h)
  have hy := unit_box (u₁.trans x₁.room.le)
  exact ⟨u₁,_,motion_bound mv hb _ W₁ g x₁ f₀ w₀ v₁ X u₁,
    read_displaced mv _ W₁ g x₁ f₀ w₀ v₁ X hy,read_physical _ W₁ g x₁ f₀ w₀ v₁ X hy⟩

#print axioms FixedRows.reads
#print axioms fixed_rows
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
