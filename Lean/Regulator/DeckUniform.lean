import DeckSpectrum
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated


def scaleLog (l : ℕ+) (r Λ θ : ℝ) :=
  |logBudget Λ (volumeCost l r) (ratioAt θ)|

/-- The chart and powers retained in the one-torus coupling fix
the logarithm price even if the move used other witnesses. -/
lemma uniform_price (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (move₀ : Move s₁ s₂ R K t c ε δ B E W₀) (B' : Branch l M β τ A)
    (price : Spectral B' t μ Λ (volumeCost l r) (ratioAt θ) h.le Z)
    (pos : PositiveChart Λ (ratioAt θ) Z V) : Prices E t c r (scaleLog l r Λ θ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pr,core,gate,cover,margin,_⟩ := move₀.data
  have k := rebranch old ht B' B price
  have nn : 0 < volumeCost l r := mul_pos (by norm_num) (shell_pos _ h)
  intro u hu W i j
  obtain ⟨pp,qq⟩ := spectral_signs k nn i
  exact prices_at gate cover margin core pr k pos pp nn.le qq (le_abs_self _) u hu W i j

def LinkCosts (s₁ s₂ : Scale l m₁ H₁) (τ t c R K r D : ℝ) (v : Level) (M : Shape) :=
  ∀ {β : ℝ} {C : Schur.Cov (fine l M)} {A P : Field (fine l M) → ℝ}
    {G : Dens (fine l M)}, v = ⟨fine l M,β,C,A,G⟩ →
    ∀ {B : Branch l M β τ A} {E : Branch l M β τ P} {W : Comparison.Window l M}
      {ε δ : ℝ}, Move s₁ s₂ R K t c ε δ B E W →
      Solved τ (fine l M) β C A ∧ Prices E t c r D

theorem link_costs (ht : 0 < τ)
    (cp : Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ v w U U') :
    LinkCosts s₁ s₂ τ t c R K r (scaleLog l r Λ θ) v w.grid := by
  cases cp with
  | @of_step M β C A G F B old step H P L η X S W T U₀ V proof =>
    intro β' C' A' P' G' e B' E' W' ε δ f
    change (⟨fine l M,β,C,A,G⟩ : Level) = ⟨fine l M,β',C',A',G'⟩ at e
    cases e
    exact ⟨old,uniform_price (h := h) old ht f B proof.2.2.2.1.spectrum proof.2.2.2.2.2.2.2.2.2.1⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
