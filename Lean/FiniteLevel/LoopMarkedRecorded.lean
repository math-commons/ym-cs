import LoopMarkedCoupled
import ActualMove

/-!
# One actual recorded transition gives both the signed packet and the original displacement lift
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

def Retains (s₀ s : Scale l m H) (G₀ : Frame.Chart) (τ : ℝ) (g : 0 < γ)
    (D K R D₀ δ₁ J₀ ρ₁ t μ Λ D₁ D₂ θ : ℝ) (n : ℕ) (z₀ : ℕ → Level) :=
  ∀ i < n, ∃ U W, Coupled s₀ s G₀ τ g D K R D₀ δ₁ J₀ ρ₁ t μ Λ D₁ D₂ θ
    (z₀ i) (z₀ (i+1)) U W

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


include pre bal hi plan he sq mv tag ret ht cv hp small rt in
theorem signed_original :
    ExactSource s E t c ε δ J.a ∧
    ∃ L : JointLift l M, Original s E t c ρ hσ L := by
  refine ⟨source_of_move pre bal hi plan he sq mv tag,?_⟩
  have cp := ret i hi
  rw [← recorded_level (last_record plan),← recorded_level tag] at cp
  obtain ⟨U,W,y⟩ := cp
  exact coupled_original (b:=c) hσ hp rt y ht cv small rfl mv

#print axioms signed_original
end YMCS.Torus.WilsonLoop.Marked.Ball
