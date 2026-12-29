import LoopMarkedFollows
/-!
# The retained integral along a schedule and compatible stationary certificates
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Torus.Vacuum YMCS.Triple
open Cells Slice Slice.Continuation Comparison
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving
open ScoreRows.Propagation.Assembly.Moving.Sequence
open Conversion Combined Combined.Axial Comparison.Window
open YMCS.Ward.Path YMCS.AnalyticHistory YMCS.MeanSeries
open Forest (Profile LawIndex component)
open Retained Forest.Repeated
open YMCS.SpectralRows YMCS.HighForm.Series
variable {l : ℕ+} {M N : Shape} {β τ t b c ε δ : ℝ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {C : Schur.Cov (fine l M)}
    {m H R K : ℝ} {s₀ s : Scale l m H} {W₀ : Comparison.Window l M}
    {Λ θ γ : ℝ} {g : 0 < γ}
    {D₁ D₂ D D₀ δ₁ J₀ ρ₁ μ : ℝ} {G₀ : Frame.Chart}
    {z₀ : ℕ → Level} {book : Ledger z₀}
    {k : ℤ} {L₀ T₀ D₃ γ₁ β₀ : ℝ} {n i : ℕ}
    {G : Dens (fine l M)} {F : Dens M} {E : Branch l M β τ (candidate i t β A G)}
    {I J : Laws (fine l M)} {T₁ : Profile (fine l M)} {hs : 0 ≤ heat τ ε}

variable (pre : PrefixBounds s₀ s τ t b c R K δ γ₁ D₃ T₀ k n z₀)
    (bal : book.Balanced s t L₀ T₀ n) (hi : i+1 ≤ n)
    (plan : Axial.Schedule (Recorded t c b k book) s₀ s R K t c τ (fun _ => δ) N β₀ k i
      ⟨fine l M,β,C,A,G⟩ I J T₁)
    (he : 0 < ε) (sq : β*ε^2 = (l.val:ℝ))
    (mv : Move s₀ s R K t c ε δ B E W₀)
    (tag : Recorded t c b k book (i+1) ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩
      (J.out W₀.cut hs))
    (ret : Retains s₀ s G₀ τ g D K R D₀ δ₁ J₀ ρ₁ t μ Λ D₁ D₂ θ n z₀)
    (ht : 0 < τ) (cv : Convertible t)
    {ρ σ : ℝ} (hp : 0 < ρ) (small : ρ * rootRate l γ Λ θ ≤ 1)
    (hσ : 0 ≤ σ) (rt : 2*σ ≤ γ)

open YMCS.Descent YMCS.Descent.Chart YMCS.Descent.Stokes YMCS.Descent.First
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.AbsoluteSeries YMCS.SeriesGradient
open YMCS.AbsoluteComposition Stable
variable {a ξ Z μ₁ r₀ t₀ : ℝ} {Y : Axis → Series Smoothing.Index}
    (w₀ : WallDisk a Y) (z₁ : 0 ≤ Z)
    (space : StageRange l τ Z μ₁ a r₀ t₀)
    (p₀ : 0 < t) (u₀ : t ≤ t₀)
    (pr : s₀.r ≤ (min γ r₀) * (1/l.val))
    (x₀ : ξ ≤ 1/4) (budget : scaleHigh s ≤ (a*uniformRadius l γ Λ θ*ξ/4)*t)
open Selection
variable {u : Companion} (c₁ : u.ready s₀ s t a ξ r₀ t₀)
    (c₂ : u.atPrefix s₀ s τ R K t n z₀)
    {H₁ : ℝ}

open Hue


def flow {test : RecordTest} {cuts : ℕ → ℝ} :
    ∀ {i v I J T}, Axial.Schedule test s₀ s R K t c τ cuts N β₀ k i v I J T →
      (Field N → ℂ) → Field v.grid → ℂ
  | _,_,_,_,_,.start v e .. => fun f => e.symm ▸ f
  | _,_,_,_,_,.next (W₀ := W) (ε := ε) past _ _ _ _ _ _ =>
    W.cut.applyK (heat τ ε) ∘ flow past

structure Channel (s : Scale l m H) (B : Branch l M β τ A)
    (E : Branch l M β τ (candidate i t β A G))
    (J : Field (fine l M) → ℂ) (c ε δ ξ Z μ₁ H₁ : ℝ) (hσ : 0 ≤ σ) where
  P : Potential l M
  S : EdgeRows l M
  D : AnglesAt l M
  cov : Schur.Cov (fine l M)
  built : Inputs.Stage l τ i (fine l M) β cov A
  rep : Representative B (gaugeCopy P) (edgeCopy S) μ₁ (Z/l.val)
  links : ∀ {k : ℤ} (p : Setup l τ k), p.s₂.r ≤ μ₁ →
    LinkForm p (transposeRows (edgeCopy S)) H₁
  follows : Descent.Chart.Follows B (gaugeCopy P) (t/2) D
  linear : derived D = transposeRows (edgeCopy S)
  quarter : Quarter hσ D
  cert : CertifiedPair s E t c ε δ ξ J D (gaugeCopy P)

inductive Plan (s₀ s : Scale l m H) (R K t c τ δ ξ Z μ₁ H₁ : ℝ) (hσ : 0 ≤ σ)
    (N : Shape) (β₀ : ℝ) (k : ℤ) : ℕ → (M : Shape) → ℝ → (Field M → ℂ) →
      ((Field N → ℂ) → Field M → ℂ) → Type where
  | start (adm : Slice.Admitted (Laws.start N β₀ k).a) :
    Plan s₀ s R K t c τ δ ξ Z μ₁ H₁ hσ N β₀ k 0 N β₀ (Laws.start N β₀ k).a id
  | next {i : ℕ} {M : Shape} {β ε : ℝ} {A : Field (fine l M) → ℝ} {G : Dens (fine l M)}
      {B : Branch l M β τ A} {E : Branch l M β τ (candidate i t β A G)}
      {J : Field (fine l M) → ℂ} {U : (Field N → ℂ) → Field (fine l M) → ℂ}
      {W : Comparison.Window l M}
      (past : Plan s₀ s R K t c τ δ ξ Z μ₁ H₁ hσ N β₀ k i (fine l M) β J U)
      (he : 0 < ε) (sq : β*ε^2 = l.val) (h : 0 ≤ heat τ ε)
      (move : Move s₀ s R K t c ε δ B E W)
      (read : Channel s B E J c ε δ ξ Z μ₁ H₁ hσ) :
    Plan s₀ s R K t c τ δ ξ Z μ₁ H₁ hσ N β₀ k (i+1) M (β/l.val)
      (W.cut.applyK (heat τ ε) J) (W.cut.applyK (heat τ ε) ∘ U)

#print axioms flow
#print axioms Channel
#print axioms Plan
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
