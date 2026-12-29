import AxialLengths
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

variable (seq : ∀ i < n, RowStep l (z₀ i) (z₀ (i+1)))

include seq in
lemma invariant (hi : i ≤ n) : boxSize (z₀ i) = boxSize (z₀ n) := by
  induction hi using Nat.decreasingInduction with
  | self => rfl
  | of_succ k h ih => exact (seq k h).2.2.trans ih

include seq in
lemma positive (hn : 0 < (z₀ n).coupling) (hi : i ≤ n) : 0 < (z₀ i).coupling := by
  rcases hi.eq_or_lt with e|e
  · rwa [e]
  rw [(seq i e).2.1]
  exact mul_pos (by positivity) (seq i e).1

lemma charged (p : Sharp l book C₂ C₃ n) (hi : i < n) (b : 0 < (z₀ (i+1)).coupling) :
    |book.offset i - book.offset (i+1)| ≤
      rateCost l C₂ C₃ * boxSize (z₀ (i+1)) * (z₀ (i+1)).coupling := by
  rw [abs_sub_comm]
  exact (p i hi).1.trans_eq (by rw [boxSize]; field_simp)

include seq in
theorem increments (hl : 2 ≤ l.val) (p : Sharp l book C₂ C₃ n)
    (ij : i ≤ j₀) (hj : j₀ ≤ n) :
    |book.offset i - book.offset j₀| ≤
      rateCost l C₂ C₃ / (l.val-1) * boxSize (z₀ n) *
        ((z₀ i).coupling - (z₀ j₀).coupling) := by
  have y : 1 < (l.val:ℝ) := by exact_mod_cast hl
  induction ij using Nat.decreasingInduction with
  | self => simp
  | of_succ j hi ih =>
    have f := hi.trans_le hj
    have x := charged p f (seq j f).1
    rw [invariant seq f] at x
    refine (abs_sub_le _ (book.offset (j+1)) _).trans ((add_le_add x ih).trans_eq ?_)
    rw [(seq j f).2.1]
    have nz := sub_ne_zero.mpr y.ne'
    field_simp
    ring

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
