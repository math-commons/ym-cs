import LoopMarkedStageLimit
/-!
# Uniform marked budgets independent of depth and shape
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

open YMCS.Marked.XJ.Match.Compatible
open YMCS.AnalyticHistory
variable {c μ : ℝ} {S₀ : EdgeRows l M} {C₀ : Schur.Cov (fine l M)}
    (ht : 0 < τ) (cen : Centre.AnalyticCentres l τ) (pμ : 0 < μ)
    (pc : 0 ≤ c) (upper : c ≤ 1/8)
    (st : Assembly.Inputs.Stage l τ n (fine l M) β C₀ A₀)
    (rep : Representative E₀ P₀ S₀ μ c)


structure StageRoom (l : ℕ+) (τ c μ a r₀ t₀ : ℝ) : Prop where
  positive : 0 < r₀
  upper : r₀ ≤ μ
  size : 0 < t₀
  preserves : ∀ t : ℝ, 0 < t → t ≤ t₀ → t ≤ a ∧ t ≤ 1 ∧ t * treePrice l μ c ≤ a
  reads : ∀ r t : ℝ, r ≤ r₀ → 0 < t → t ≤ t₀ → StageWindow l τ c μ r t

include ht cen pμ pc upper in
theorem stage_room (pa : 0 < a) :
    ∃ r₀ t₀ : ℝ, StageRoom l τ c μ a r₀ t₀ := by
  obtain ⟨r₀,t₁,x,y,k,z⟩ := uniform_gauges ht cen pμ pc upper
  refine ⟨r₀,min (min a 1) (min (a/(max 1 (treePrice l μ c))) t₁),
    x,k,by positivity,?_,?_⟩
  · intro t p q
    obtain ⟨u,v⟩ := le_min_iff.mp q
    obtain ⟨w,_⟩ := le_min_iff.mp v
    exact ⟨(le_min_iff.mp u).1,(le_min_iff.mp u).2,
      (mul_le_mul_of_nonneg_left (le_max_right 1 _) p.le).trans
        ((le_div_iff₀ (by positivity)).mp w)⟩
  intro r t hr p q
  exact z r t hr p (q.trans ((min_le_right _ _).trans (min_le_right _ _)))

variable {r₀ t₀ : ℝ} (space : StageRoom l τ c μ a r₀ t₀)
  (pr : 2 * rateOut s ≤ r₀) (pt : 0 < t) (t₁ : t ≤ t₀)
  (x₁ : Original s E t b ρ (rate_pos s).le L)
  (x₀ : ξ ≤ 1/4) (small : scaleHigh s ≤ (a*ρ*ξ/4)*t)

include space pr pt t₁ x₁ x₀ small mv src hb st rep pc w₀ in
theorem stage_pair :
    ∃ D : AnglesAt l M, Chart.Follows E₀ P₀ (t/2) D ∧
       derived D = transposeRows S₀ ∧ CertifiedPair s E t b ε δ ξ G D P₀ := by
  obtain ⟨lo,top,scaled⟩ := space.preserves t pt t₁
  obtain ⟨D,h,e,u⟩ := represented (rate_pos s).le pc st rep pt lo top scaled
    (pr.trans space.upper) (space.reads _ _ pr pt t₁) x₁.radius x₀ small
  exact ⟨D,h,e,paired_gauge mv src hb h w₀ x₁ u⟩

#print axioms stage_room
#print axioms stage_pair
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
