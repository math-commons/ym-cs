import DeckRound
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


variable {η γ cost : ℝ} {A₁ : Field M → ℝ} {A₂ : Field N → ℝ}
  {J₀' : Laws M} {J₂ : Laws N} {β' : ℝ}
  (ht : 0 < τ) (pc : 0 < c) (cb : c < b)
  (budget : FoldBudget l k t c η γ D cost μ)
  (base₀ : CutPath l τ t c b δ η γ D k n β A₁ J₀')
  (full₀ : CutPath l τ t c b δ η γ D k n β' A₂ J₂)
  (a₀ : Double M N) (he : β = β') (height : Tall m₀ M) (large : 4 ≤ m₀)

include ht pc cb budget base₀ full₀ a₀ he height large

/-- Independent choices of branches and windows at every level are
allowed. The inverse coupling fixes the high temperature uniquely. -/
theorem fold_all :
    FoldedAt l cost μ t c m₀ a₀ A₁ A₂ J₀' J₂ := by
  induction base₀ generalizing N m₀ β' with
  | start M β =>
    cases full₀ with
    | start N β' =>
      subst β'
      exact fold_start a₀ budget height large β
  | @next n M β ε A P B E J W hist positive rad step hs layer ih =>
    cases full₀ with
    | @next n' N β' ε' A' P' B' E' J' W' hist' positive' rad' step' hs' layer' =>
      have g : 0 < (l.val:ℝ) := by positivity
      have k : β = β' := (div_left_inj' g.ne').mp he
      subst β'
      have q : 0 < β := pos_of_mul_pos_left (step.trans_gt g) (sq_nonneg _)
      have a : ε = ε' := by
        have d := mul_left_cancel₀ q.ne' (step.trans step'.symm)
        nlinarith only [d,positive,positive']
      subst ε'
      have b₁ := ih hist' (a₀.finer l) rfl (finer_height height l)
        (large.trans (Nat.le_mul_of_pos_left _ l.property))
      exact fold_round a₀ ht pc cb budget layer layer' height positive rad b₁

theorem fold_centers (hl : 2 ≤ l.val) :
    let bound := 4*Forest.coverReserve cost μ 4 * count M
    2*Real.log (J₀'.e 1)-Real.log (J₂.e 1) ≤ bound ∧
      2*Real.log (J₀'.p 1)-Real.log (J₂.p 1) ≤ bound := by
  have z := (fold_all ht pc cb budget base₀ full₀ a₀ he height large).2.2.2
  have n := (bill_nn k).trans budget.charge
  have a : 1 ≤ (m₀:ℝ) := by exact_mod_cast (show 1 ≤ m₀ by omega)
  have y := angles_center a₀ pc.le budget.gate
  exact ⟨(z false).center hl n budget.frequency a le_rfl y,
    (z true).center hl n budget.frequency a le_rfl y⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
