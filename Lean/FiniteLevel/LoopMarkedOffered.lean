import LoopMarkedScheme
/-!
# Joint response for any small linear representative, with one link bound
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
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

def Offered (l : ℕ+) (τ Z μ₁ H₁ : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Assembly.Inputs.Stage l τ n (fine l M) β C A → ∀ B : Branch l M β τ A,
    ∃ P S, Representative B P S μ₁ (Z/l.val) ∧
      ∀ {k : ℤ} (p : Setup l τ k), p.s₂.r ≤ μ₁ → LinkForm p (transposeRows S) H₁

def PairedHere {A' : Field (fine l M) → ℝ} (s : Scale l m H) (t c ε δ ξ Z μ₁ H₁ : ℝ)
    (B : Branch l M β τ A) (E : Branch l M β τ A') (J : Laws (fine l M)) :=
  (∃ P S, Representative B P S μ₁ (Z/l.val) ∧
      ∀ {k : ℤ} (p : Setup l τ k), p.s₂.r ≤ μ₁ → LinkForm p (transposeRows S) H₁) ∧
  (∀ P S, Representative B P S μ₁ (Z/l.val) →
    ∃ D : AnglesAt l M, Chart.Follows B P (t/2) D ∧ derived D = transposeRows S ∧
      CertifiedPair s E t c ε δ ξ J.a D P)

include pre bal hi plan he sq mv tag ht w₀ z₁ space p₀ x₀ c₁ c₂ in
theorem Companion.any_pair (h₁ : Offered l τ Z μ₁ H₁) :
    PairedHere s t c ε δ ξ Z μ₁ H₁ B E J := by
  have st := current_stage pre hi plan mv tag
  refine ⟨h₁ st B,?_⟩
  intro P S rep
  obtain ⟨v,y,w,q⟩ := c₁
  have lo := w.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hi₁ := w.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  obtain ⟨src,L,h⟩ := signed_uniform pre bal hi plan he sq mv tag c₂ ht v lo
  exact stage_pair mv src pre.live w₀ (by positivity) st rep space.room
    (full_rate (pre.same.le.trans hi₁)) p₀ y h x₀ q

#print axioms Companion.any_pair
end YMCS.Torus.WilsonLoop.Marked.Ball
