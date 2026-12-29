import ContrastDomains
import ContrastValues
import ContinueContrast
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

variable {z₀ : ℕ → Level} {i : ℕ} {a : ℝ} {book : Ledger z₀}
  {C₂ C₃ : ℝ}
variable {H' : Stages z₀} (data₁ : Refined book s₂.disk.data.pos t C₂ n H')
    (pay : book.Balanced s₂ t L₀ T₀ n) (p : 0 < t)
    (pos : ∀ i ≤ n, 0 < (z₀ i).coupling)
    (mono : ∀ i j, i ≤ j → j ≤ n → (z₀ j).coupling ≤ (z₀ i).coupling)

/-- Chapter 5, (1a) and the row price (1b). No sum over volumes
is used to control a centered row. -/
def Priced (book : Ledger z₀) (h : 0 < r) (t C₂ C₃ : ℝ) (n : ℕ) :=
  ∃ (H : Stages z₀) (X : ∀ i, YMCS.AnalyticHistory.Family (z₀ i).grid),
    Refined book h t C₂ n H ∧ X 0 = 0 ∧
    (∀ i < n, X (i+1) = (book.W i).run (X i) + combine (centered (H i))) ∧
    ∀ i ≤ n, RealStored h (t/2) (C₃/(z₀ i).coupling) (X i) ∧
      ∀ u, ‖u‖ < 1 → discrepancy (book.rows i) u = (sumAt (X i) u).re

include data₁ pay p pos mono in
theorem priced {A' ε' c' d' : ℝ} {n' : ℕ}
    (W : ∀ i, Sub (z₀ i) (z₀ (i+1)))
    (near : ∀ i < n, CloseMaps s₂.disk.data.pos A' ε' (W i) (book.W i))
    (cost : YMCS.AnalyticHistory.Window s₂.r A' ε' 0 (2*C₂) C₃ c' d' n')
    (tests : ∀ i ≤ n, ∀ j, ∀ a : j ≤ i, i-j = n' →
      YMCS.AnalyticHistory.Tested s₂.disk.data.pos c' d' (pieceMap W j i a)) :
    Priced book s₂.disk.data.pos t C₂ C₃ n := by
  obtain ⟨D,domains⟩ := comparison_domains data₁
  have use₁ := three_discrepancy (M := fun i => (z₀ i).grid)
    W book.W D (fun i => (z₀ i).coupling)
    (fun i => centered (H' i) .signed) (fun i => centered (H' i) .empty)
    (fun i => centered (H' i) .paired) (loci book H') (fun i => discrepancy (book.rows i))
    pos mono (half_pos p).ne' near cost tests (fun _ h => h)
  have one := use₁ fun i hi => ⟨(domains i hi).1,(domains i hi).2 .signed,
    (domains i hi).2 .empty,(domains i hi).2 .paired,(data₁ i hi).1.fixes p,fun _ z => z⟩
  obtain ⟨X,x,step,h⟩ := one
  refine ⟨H',X,data₁,x,fun i _ => step i,?_⟩
  intro i hi
  obtain ⟨⟨a,b⟩,u⟩ := h i hi
  refine ⟨⟨a,D i,b⟩,fun v hv => continue_contrast _ _ ?_ hv⟩
  filter_upwards [loci_near data₁ pay p i hi] with v y
  exact u v y

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
