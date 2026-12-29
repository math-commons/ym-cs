import LoopStepStopFixed
import RealSpectralDisk
/-!
# Uniform angular rows for the actual inverse square root on every coupled move
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Stop
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined
open YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open YMCS.Descent
open ScoreRows.Propagation.Assembly.Moving.Sequence (Level)
open Forest.Fold (roomier)
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k} {γ K : ℝ}

open YMCS.Torus.Cells
open Comparison Comparison.Window
open ScoreRows ScoreRows.Propagation
open ScoreRows.Propagation.Assembly ScoreRows.Propagation.Assembly.Moving
open ScoreRows.Propagation.Assembly.Moving.Sequence
open Forest (Profile)
open Retained Forest.Repeated
open YMCS.AnalyticHistory Conversion

variable {M : Shape} {n i : ℕ} {z : ℕ → Level} {u : Ledger z}
  {H : ℝ} {v : Level} {I J : Laws v.grid} {T : Profile v.grid}

open YMCS.SpectralRows YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {r δ D₁ D₂ θ μ t β c Λ D D₀ J₀ ρ : ℝ} {h : 0 < r}
  {A₀ : Frame.Chart} {w : Level} {U U' : Sub v w}

def rootRows (h : 0 < r) {P : Field (fine l M) → ℝ} (E : Branch l M β τ P)
    (t c Λ θ : ℝ) :=
  ∃ V : SeriesMat l M, YMCS.KernelRows.Rows (geo l M h.le) V (rootRate l r Λ θ) ∧
    ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ c → ∃ hw : Propagation.Box (enter t u),
      ∀ W : CoreForm E t u,
        YMCS.Jacobian.read (unitPoint _ hw) V = mat (YMCS.HighForm.root W.symm)

theorem recover {C : Schur.Cov (fine l M)} {A P : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {E : Branch l M β τ P} {W₀ : Comparison.Window l M}
    {ε δ₀ : ℝ} {Z : SeriesMat l M}
    (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (mv : Move s₁ s₂ R K t c ε δ₀ B E W₀)
    (B' : Branch l M β τ A)
    (pay : Spectral B' t μ Λ (volumeCost l r) (ratioAt θ) h.le Z)
    (a : 0 < Λ) (b : 0 ≤ ratioAt θ) :
    rootRows h E t c Λ θ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pr,core,gate,cover,margin,_⟩ := mv.data
  have y := rebranch old ht B' B pay
  obtain ⟨V,_,d,_,f⟩ := on_real_disk h.le B y a b
  refine ⟨V,fun i => (d i).trans (le_max_right _ _),?_⟩
  intro u hu
  have w := hu.trans_lt margin
  have p := unit_box (gate.inside (w.trans cover.2.1).le |>.trans (w.trans cover.2.1).le)
  exact ⟨p,root_readback gate cover core w pr y f p⟩

theorem root_coupled (ht : 0 < τ)
    (cp : Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t μ Λ D₁ D₂ θ v w U U')
    (a : 0 < Λ) (b : 0 ≤ ratioAt θ) :
    ∀ {β : ℝ} {C : Schur.Cov (fine l w.grid)} {A P : Field (fine l w.grid) → ℝ}
      {G : Dens (fine l w.grid)}, v = ⟨fine l w.grid,β,C,A,G⟩ →
      ∀ {B : Branch l w.grid β τ A} {E : Branch l w.grid β τ P} {W : Comparison.Window l w.grid}
        {ε δ₀ : ℝ}, Move s₁ s₂ R K t c ε δ₀ B E W →
        rootRows h E t c Λ θ := by
  cases cp with
  | @of_step M β C A G F B old step H P L η X S W T U₀ V proof =>
    intro β' C' A' P' G' e B' E' W' ε δ' f
    change (⟨fine l M,β,C,A,G⟩ : Level) = ⟨fine l M,β',C',A',G'⟩ at e
    cases e
    exact recover old ht f B proof.2.2.2.1.spectrum a b

end Stop

end Step

#print axioms Step.Stop.recover
#print axioms Step.Stop.root_coupled

end YMCS.Torus.WilsonLoop.Time
