import AxialStep
import PricedSchedule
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

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ u₀ : ℝ}

/-- Dimensionless physical volume. This is invariant under a change of grid. -/
def boxSize (v : Level) := Fintype.card (Site v.grid) / v.coupling^3

def Sharp (l : ℕ+) (book : Ledger z₀) (C₂ C₃ : ℝ) (n : ℕ) :=
  ∀ i < n, |book.offset (i+1) - book.offset i| ≤
    rateCost l C₂ C₃ * Fintype.card (Site (z₀ (i+1)).grid) / (z₀ (i+1)).coupling^2 ∧
    SourceRows.Step (book.offset i - book.offset (i+1)) (z₀ (i+1)).coupling
      (boxSize (z₀ (i+1))) (rateCost l C₂ C₃)

lemma large (hb : 0 < β) (d : 0 ≤ C₃) (u : 0 ≤ C₂)
    (e : (Real.sqrt β)⁻¹ ≤ Real.sqrt (speed C₂ C₃)) :
    1 ≤ speed C₂ C₃ * β := by
  have y := pow_le_pow_left₀ (by positivity) e 2
  rw [inv_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (speed_pos u d).le] at y
  rwa [← inv_le_iff_one_le_mul₀ hb]

theorem record (m : 1 ≤ D) (d : 0 ≤ C₃)
    (limit : 1 ≤ speed (highPrice l u₀) C₃ * (z₀ n).coupling)
    (mono : ∀ i j, i ≤ j → j ≤ n → (z₀ j).coupling ≤ (z₀ i).coupling)
    (cap : ∀ i < n, cuts i ≤ u₀) (pay : book.Balanced s₂ t L₀ T₀ n)
    (r : ∀ i < n, Rate l s₂.disk.data.pos t L₀ T₀ D (cuts i) u₀ (z₀ i).coupling
      (z₀ (i+1)).coupling (book.W i) (book.g i))
    (a : Priced book s₂.disk.data.pos t (highPrice l u₀) C₃ n) :
    Sharp l book (highPrice l u₀) C₃ n := by
  obtain ⟨_,X,_,_,_,f⟩ := a
  have hp : 0 ≤ highPrice l u₀ := by unfold highPrice; positivity
  intro i hi
  have g := limit.trans (mul_le_mul_of_nonneg_left
    (mono (i+1) n hi le_rfl) (speed_pos hp d).le)
  have src := r i hi C₃ d m (cap i hi) g (pay.1 i hi.le) (pay.2 i hi).2
    (f i hi.le).1 (f i hi.le).2
  have hb := pos_of_mul_pos_right (zero_lt_one.trans_le g) (speed_pos hp d).le
  rw [← neg_sub (book.offset (i+1)) (book.offset i),book.offset_next]
  refine ⟨?_,src⟩
  have p := YMCS.SourceRows.increment src hb (by positivity)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hb.ne'),abs_neg] at p
  exact p

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
