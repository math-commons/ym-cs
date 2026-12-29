import LoopMarkedStageRoom
import FluxLimit
import CentreDisk
/-!
# Uniform choice of gauge and link rows on large odd dilations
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


structure StageRange (l : ℕ+) (τ Z μ a r₀ t₀ : ℝ) : Prop where
  positive : 0 < μ
  rows : LinkInterpolation l τ Z μ
  room : StageRoom l τ (Z/l.val) μ a r₀ t₀

include ht in
theorem stage_range :
    ∃ a : ℝ, ∃ Y, WallDisk a Y ∧
    ∃ Z L : ℝ, 0 ≤ Z ∧ ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ μ r₀ t₀, StageRange l τ Z μ a r₀ t₀ := by
  obtain ⟨a,Y,h⟩ := wall_disk
  obtain ⟨Z,L,z,v⟩ := Flux.uniform_links ht
  obtain ⟨R,u⟩ := Centre.uniform_centres ht
  refine ⟨a,Y,h,Z,max (max L R) (8*Z),z,?_⟩
  intro l odd high large
  obtain ⟨f,p⟩ := max_lt_iff.mp large
  obtain ⟨q,d⟩ := max_lt_iff.mp f
  obtain ⟨μ,w,j⟩ := v l odd high q
  have cen := u l odd (by omega) d
  have m : Z/l.val ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨r₀,t₀,s⟩ := stage_room ht cen w (by positivity) m h.pos
  exact ⟨μ,r₀,t₀,w,j,s⟩

#print axioms stage_range
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
