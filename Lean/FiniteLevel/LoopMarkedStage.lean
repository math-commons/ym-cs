import LoopMarkedGaugePair

/-!
# Stationary angular representatives with small true-site costs uniformly over all classical stages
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


def StageWindow (l : ℕ+) (τ c μ r t : ℝ) :=
  ∀ hr : 0 ≤ r,
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Assembly.Inputs.Stage l τ n (fine l M) β C F →
    ∀ (B : Branch l M β τ F) (P : Potential l M) (S : EdgeRows l M),
      Representative B P S μ c →
      ∃ D : AnglesAt l M, Chart.Follows B P (t/2) D ∧
        derived D = transposeRows S ∧
        ∀ j : AngleSlot (fine l M), cost (Chart.weight hr j.1.1) (D j) ≤ 1/4

include ht cen pμ pc upper in
theorem uniform_gauges :
    ∃ r₀ t₀ : ℝ, 0 < r₀ ∧ 0 < t₀ ∧ r₀ ≤ μ ∧
      ∀ r t : ℝ, r ≤ r₀ → 0 < t → t ≤ t₀ → StageWindow l τ c μ r t := by
  obtain ⟨r₁,h₁,t₁,Z₀,p₁,_,s₁⟩ := cen
  obtain ⟨a₁,y,turns⟩ := turn_disk
  obtain ⟨d,z,d₁,e,f,z₁,g,k⟩ := common_size y t₁ Z₀ (gaugeSize l μ c) p₁
  refine ⟨min μ r₁,min z (z^2/8),lt_min pμ h₁,by positivity,min_le_left _ _,?_⟩
  intro r t hr p₀ b₀ hr₀ n M β C F st₀ B P S q₁
  obtain ⟨hμ,z₂⟩ := le_min_iff.mp hr
  obtain ⟨Y,q,g₁⟩ := s₁ st₀ B
  obtain ⟨V,g₂⟩ := raw_series hr₀ h₁ z₂ q g₁ p₁ d₁ e f k
  obtain ⟨W,w₁⟩ := wide_series hr₀ hμ y turns pc q₁ g₂ z₁ g
  obtain ⟨u₁,u₂⟩ := le_min_iff.mp ((half_le_self p₀.le).trans b₀)
  have old := Assembly.Inputs.solved st₀
  have follows := shrink_follows w₁ old ht q₁ z₁ (half_pos p₀) u₁
  refine ⟨_,follows,follows.derivative (half_pos p₀) old ht q₁,?_⟩
  intro j
  have y₁ : (t/2)/z^2 ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact (shrink_cost w₁ hμ q₁ z₁ (half_pos p₀) u₁ j).trans
    ((add_le_add upper y₁).trans (by norm_num))

#print axioms uniform_gauges
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
