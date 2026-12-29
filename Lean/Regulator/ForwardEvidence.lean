import ForwardSchedule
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

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

variable {C₀ c₀ t₀ P₀ γ r₀ ρ₀ : ℝ}
variable (plan : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')

/- On fixed physical volume, the unrestricted induction and the one
link-ball test supply all the earlier positive inputs of CoreAt. -/
include plan in
theorem Schedule.evidence (hl : 2 ≤ l.val) (ht : 0 < τ) (hr : 0 ≤ r₀)
    (p : Forest.Prices c₀ D)
    (step : ∀ B ≥ B₀, Forest.ReturnRange l τ r₀ ρ₀ k m₀ P₀ γ B)
    (above : B₀ ≤ v.coupling) (tall : Forest.Tall m₀ v.grid)
    (size : boxSize v ≤ P₀)
    (h : Schedule.admits r₀ ρ₀ plan)
    (e : Schedule.every (BallTest C₀ c₀ t₀) plan) :
    Schedule.tails (Forest.rejectionRate l γ) t₀ (Forest.slope C₀ 0 D) plan := by
  induction plan with
  | start => trivial
  | @next i M β C A G F B I J T E W ε past a _ w hs _ _ ih =>
    change B₀ ≤ β/l.val at above
    have rb := step _ above
    have bm := zero_lt_one.trans_le rb.large
    have b : β = (l.val:ℝ)*(β/l.val) := by
      have m : (0:ℝ) < l.val := by positivity
      rw [mul_div_cancel₀ _ m.ne']
    have low : β/l.val ≤ β := by
      have g : 1 ≤ (l.val:ℝ) := by exact_mod_cast (show 1 ≤ l.val by omega)
      exact (le_mul_of_one_le_left bm.le g).trans_eq b.symm
    change Forest.Tall m₀ M at tall
    change (Fintype.card (Site M):ℝ) / (β/l.val)^3 ≤ P₀ at size
    have u := Forest.tall_prev hl tall
    have v : Forest.Tall m₀ (fine l M) := fun j =>
      (Nat.le_mul_of_pos_left m₀ (by decide : 0 < 2)).trans (u j)
    have f : Forest.count M ≤ P₀ * (β/l.val)^3 := (div_le_iff₀ (by positivity)).mp size
    refine ⟨ih (above.trans low) v ?_ h.1 e.1,?_,?_⟩
    · change (Fintype.card (Site (fine l M)):ℝ) / β^3 ≤ P₀
      rw [length_step]
      exact size
    · have old := past.chain ht h.1
      change Forest.ForwardHistory l τ r₀ ρ₀ k i β _ I J at old
      have x := rb.fail hl hr (n := i) (I := I) (J := J) (W := Laws.start N β₀ k)
        (by rw [← b]; exact old) tall f h.2 hs (heat_step a ht w)
      rwa [← b] at x
    · intro j
      have pair := past.ball_pair e.1 j
      have y := past.run.forget.realized.1
      exact (pair.moments p (rb.large.trans low) y.run
        (Laws.initial _ _ _) (Laws.actual_positive _ _ _)).mixture

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
