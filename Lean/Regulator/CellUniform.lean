import CellMulti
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


/-- A fixed dilation and a fixed integer level. The rate precedes
the minimum count, the defect, the coupling and the number of steps. -/
theorem ByMatrices.envelopes (d : ByMatrices l τ k) (hl : 32 ≤ l.val) (ht : 0 < τ) :
    ∃ (m₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ m : ℕ+, m₀ ≤ m.val →
      ∃ A : ℝ, 0 ≤ A ∧ Envelope l τ k m.val α A := by
  obtain ⟨p,_,_,_,_,_,_,q⟩ := d
  refine ⟨max 58 p.m,_,Forest.good_pos p.power ht p.small,?_⟩
  intro m w
  obtain ⟨v,h⟩ := max_le_iff.mp w
  obtain ⟨f,y⟩ := (q m h (by omega)).1
  have g := compare_finite (f := f) (by omega) v
    ⟨_,Eventually.of_forall fun β b n => (y β b n).2.2.2⟩ (cells _ _ _)
  exact varying v hl ht g

theorem Envelope.fixed {m : ℕ} {A α : ℝ} (e : Envelope l τ k m α A)
    (p : 0 < α) {s : ℝ} (q : 0 < s) :
    ∀ᶠ B : ℝ in atTop, ∀ n : ℕ, ∀ {N M : Shape} {W : Laws N} {X Y : Laws M} {r ρ : ℝ},
      Forest.ForwardHistory l τ r ρ k n B W X Y → Tall (2*m) M →
      Forest.Faces W X s (α*s/2*B) := by
  filter_upwards [e,Forest.log_threshold A (show 0 < α*s/2 by positivity)] with B a b
  intro n N M W X Y r ρ u w
  have t := u.free s
  have h := (t.process.pairs t.original.1).1
  exact Forest.faces_mono h t.original.2.1 (a.2 n u w s q.le) le_rfl
    (by linarith only [b,Real.log_nonneg a.1])

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
