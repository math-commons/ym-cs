import LoopMarkedShockMean
import LoopStepStopRoot

/-!
# Uniform retained rates for the original frame on any recorded coupled transition
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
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
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {γ L₀ : ℝ} {hγ : 0 ≤ γ} {V : SeriesMat l M}

open YMCS.RowSubstitution
variable (disk₀ : RootDisk E t b hγ L₀ V) {ρ : ℝ} (hp : 0 < ρ)
    (room : ρ * L₀ ≤ 1) (a : 2*σ ≤ γ)
    {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b) (B : CoreForm E t v)
    {J : Type} (p : J → Point (fine l M) 1)

open YMCS.Torus.WilsonLoop.Time.Step.Stop
open ScoreRows.Propagation.Assembly.Moving.Sequence
open YMCS.SpectralRows YMCS.HighForm.Series
variable {Λ θ : ℝ} {g : 0 < γ}
    {D₁ D₂ D D₀ δ₁ J₀ ρ₁ μ : ℝ}
    {u w : Level} {U₁ U₂ : Sub u w} {G₀ : Frame.Chart}
    (cp : Coupled s₀ s G₀ τ g D K R D₀ δ₁ J₀ ρ₁ t μ Λ D₁ D₂ θ u w U₁ U₂)


include mv in
lemma RootDisk.of_stop (q₀ : rootRows g E t b Λ θ) :
    ∃ V₁ : SeriesMat l M, RootDisk E t b g.le (rootRate l γ Λ θ) V₁ := by
  obtain ⟨V₁,a₁,c₁⟩ := q₀
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,gate,cover,margin,_⟩ := mv.data
  refine ⟨V₁,gate,margin.trans cover.2.1,a₁,?_⟩
  intro z hz _ B₁
  exact (c₁ z hz).choose_spec B₁

include cp in
lemma coupled_signs : 0 < Λ ∧ 0 ≤ ratioAt θ := by
  cases cp with
  | @of_step M β C A G F B old step H P L η X S W T U₀ V proof =>
    exact Ball.spectral_signs proof.2.2.2.1.spectrum proof.2.2.2.2.2.2.2.2.2.1

include cp a hp in
theorem coupled_original (ht : 0 < τ) (cv : Convertible t)
    (small : ρ * rootRate l γ Λ θ ≤ 1) :
    ∀ {β : ℝ} {C : Schur.Cov (fine l w.grid)} {A P : Field (fine l w.grid) → ℝ}
      {G : Dens (fine l w.grid)}, u = ⟨fine l w.grid,β,C,A,G⟩ →
      ∀ {B : Branch l w.grid β τ A} {E : Branch l w.grid β τ P} {W : Comparison.Window l w.grid}
        {ε δ₀ : ℝ}, Move s₀ s R K t b ε δ₀ B E W →
        ∃ L : JointLift l w.grid, Original s E t b ρ hσ L := by
  intro β₁ C₁ A₁ P₁ G₁ q₁ B₁ E₁ W₁ ε₁ δ₂ mv₁
  obtain ⟨a₁,a₂⟩ := coupled_signs cp
  obtain ⟨_,k⟩ := RootDisk.of_stop mv₁ (root_coupled ht cp a₁ a₂ q₁ mv₁)
  exact Original.ofDisk hσ k hp small a s cv

#print axioms RootDisk.of_stop
#print axioms coupled_signs
#print axioms coupled_original
end YMCS.Torus.WilsonLoop.Marked.Ball
