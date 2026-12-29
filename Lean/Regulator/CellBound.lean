import CellPhysical
import CellUniform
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


open Smoothing.MatrixData Criterion VacuumDensity Inputs


open Forest (FaceEstimate FixedDefect)

theorem Envelope.physical {m : ℕ} {A α : ℝ} (e : Envelope l τ k m α A) (ht : 0 < τ) :
    FaceEstimate l ht k (2*m) α A := by
  obtain ⟨B₀,h⟩ := eventually_atTop.1 e
  refine ⟨B₀,(h _ le_rfl).1,?_⟩
  intro B b p n M w X
  obtain ⟨N,W,t⟩ := Forest.runs l ht k n M p
  obtain ⟨u,y,_⟩ := Forest.canonical_totals t
  have z := h _ b
  refine ⟨u,y,?_⟩
  intro i s a
  have c := Forest.chances (Forest.normalized t (z.2 n t w s a)) i
  rwa [Forest.factor_price (zero_lt_one.trans_le z.1)] at c

theorem ByMatrices.plaquettes (d : ByMatrices l τ k) (hl : 32 ≤ l.val) (ht : 0 < τ) :
    ∃ (m : ℕ) (α A : ℝ), 0 < m ∧ 0 < α ∧ 0 ≤ A ∧
      FaceEstimate l ht k m α A ∧ ∀ s : ℝ, 0 < s → FixedDefect l ht k m α s := by
  obtain ⟨m,α,p,z⟩ := d.envelopes hl ht
  let m' : ℕ+ := ⟨m+1,Nat.succ_pos _⟩
  obtain ⟨A,v,h⟩ := z m' (Nat.le_succ _)
  have u := h.physical ht
  exact ⟨2*m'.val,α,A,by positivity,p,v,u,fun _ q => u.fixed p q⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
