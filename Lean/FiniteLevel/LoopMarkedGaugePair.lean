import LoopMarkedGaugeRead

/-!
# One prescribed representative for both signed comparison estimates and all marked matrix tests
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


variable (k : FixedRows s E t b ε δ ξ D₀ P₀ L)

include k in
theorem FixedRows.identity (W : CoreForm E t 0) (X : Modes l M)
    (h : X ∈ Gibbs.box (Free l M) (δ/ε)) (hb₀ : 0 ≤ b) :
    ∃ y : Row (fine l M), ‖y‖ ≤ b ∧ expPoint t y = displaced W ε X ∧
      ∀ z : Propagation.Box (physicalRow s ε X 0), ∀ i,
        evaluate (unitPoint _ z) (L i) = (y i : ℂ) := by
  obtain ⟨_,y,m₁,eq,f₁⟩ := k.actual 0 (by simpa using hb₀) W X h
  refine ⟨y,m₁,?_,f₁⟩
  rw [eq,gauge_zero]
  funext e
  simp [rotate]

variable (x₁ : Original s E t b ρ (rate_pos s).le L)
    (v₁ : StableWindow s (rate_pos s).le P₀ D₀ a t ρ ξ)

def CertifiedPair (s : Scale l m H) (E : Branch l M β τ A) (t b ε δ ξ : ℝ)
    (G : Field (fine l M) → ℂ) (D : AnglesAt l M) (P : Potential l M) :=
  ∃ L : JointLift l M, ∃ O : First l M,
    FixedRows s E t b ε δ ξ D P L ∧ ExactFirst s E t b ε δ G O ∧
      PairedStep s E t b ε δ G L O

include mv src hb x₁ f₀ w₀ v₁ in
theorem paired_gauge :
    CertifiedPair s E t b ε δ ξ G D₀ P₀ := by
  have h := fixed_rows mv src hb f₀ w₀ x₁ v₁
  obtain ⟨O₁,first⟩ := choose_first src
  exact ⟨_,O₁,h,first,paired_of_lift hb first h.reads mv.returns.forms⟩

#print axioms FixedRows.identity
#print axioms paired_gauge
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
