import ForwardTuning
import AxialEnergyIteration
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


def AllEnter (s₁ s₂ : Scale l 1 1) (R K t b c ε τ : ℝ) (k : ℤ)
    (n : ℕ) (z : ℕ → Level) (m₀ : ℕ) (r₀ : ℝ) :=
  Forest.Tall m₀ (z n).grid →
    ∀ (book : Ledger z) (I J : Laws (z n).grid) (T' : Profile (z n).grid)
      (plan : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ (fun _ => ε)
        (z 0).grid (z 0).coupling k n (z n) I J T'), Schedule.admits r₀ r₀ plan

theorem constant_description {s₁ s₂ : Scale l 1 1}
    {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
    (w : Description s₁ s₂ R K t a d τ cuts k L₀ T₀ C₂ C₃ n z₀ W)
    (ht : 0 < t) (ha : 0 < a) (ad : a < d) (hd : d < 1)
    (res : Reserve t a b c r s₂ ε) (p₃ : 0 ≤ C₃)
    (pos : ∀ j ≤ n, 0 < (z₀ j).coupling)
    (cut : Propagation.Assembly.Moving.Sequence.Cut ε n z₀ cuts) :
    EnergyRun s₁ s₂ R K t a b c r d τ L₀ T₀ C₂ C₃ k n z₀ W cuts := by
  obtain ⟨u,hW,pay,low,sharp,seen⟩ := w
  obtain ⟨y,_,ins⟩ := inscribe ht ha
  apply energy_run (q := y) res ad hd p₃ pos _ cut
  refine ⟨u,hW,pay,low,sharp,?_⟩
  intro j hj
  obtain ⟨I,J,T,run,exp⟩ := seen j hj
  obtain ⟨tag,reg,good,sub,mass⟩ := run.forget.identifies
  refine ⟨_,_,_,run,reg,good,sub,mass,?_,exp⟩
  intro V small i
  obtain ⟨x,g,rfl⟩ := ins small
  exact ⟨(exp i).1.2 _ (g.trans_lt ad),(tag _ ⟨x,by simpa using g,rfl⟩ i).symm⟩

/-- Fixed physical cut. Both constants for entering the actual charts
precede the choice of coupling, period and depth. -/
def EntryIteration (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (s₁ s₂ : Scale l 1 1) (R K t a b c r d ε L T C₂ C₃ : ℝ)
    (m₀ : ℕ) (r₀ : ℝ),
    0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < t ∧ a < d ∧ d < 1 ∧ 0 < r₀ ∧
    Reserve t a b c r s₂ ε ∧
    ∀ (n : ℕ) (M : Shape) (β : ℝ), 0 < β → (Real.sqrt β)⁻¹ ≤ ε →
    ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      EnergyRun s₁ s₂ R K t a b c r d τ L T C₂ C₃ k n z W (fun _ => ε) ∧
      AllEnter s₁ s₂ R K t b c ε τ k n z m₀ r₀

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
