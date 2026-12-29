import LoopMarkedStageRange
/-!
# Recovering the actual stationary stage even on a partial recorded history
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
open Stable

include pre in
lemma prefix_stage {v : Level} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}
    (path : Axial.Schedule (Recorded t c b k book) s₀ s R K t c τ (fun _ => δ)
      N β₀ k i v I₁ J₁ T') (depth : i ≤ n)
    (ok : Solved τ v.grid v.coupling v.cov v.action) :
    Inputs.Stage l τ i v.grid v.coupling v.cov v.action := by
  induction path with
  | start v _ _ status =>
    have w := pre.init
    rw [← recorded_level status] at w
    rw [w.2.1,w.2.2]
    exact .start _ w.1
  | @next j _ _ _ _ _ _ B _ _ _ _ _ _ old _ _ _ _ push state ih =>
    have link : LinkCosts s₀ s τ t c R K γ₁ D₃ (z₀ j) (z₀ (j+1)).grid := pre.spectrum j depth
    rw [← recorded_level state] at link
    have yes := (link (recorded_level (last_record old)).symm push).1
    exact .step (ih (Nat.le_of_succ_le depth) yes) B ok

include pre hi plan mv tag in
theorem current_stage : Inputs.Stage l τ i (fine l M) β C A := by
  have link : LinkCosts s₀ s τ t c R K γ₁ D₃ (z₀ i) (z₀ (i+1)).grid := pre.spectrum i hi
  rw [← recorded_level tag] at link
  exact prefix_stage pre plan (Nat.le_of_succ_le hi)
    (link (recorded_level (last_record plan)).symm mv).1

#print axioms prefix_stage
#print axioms current_stage
end YMCS.Torus.WilsonLoop.Marked.Ball
