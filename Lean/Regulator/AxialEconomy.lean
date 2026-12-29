import AxialCalibration
import GridPath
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
  (sharp : Sharp l book C₂ C₃ n)
variable {bgt : Comparison.Budget}

/-- A budget for the actual geometric ladder, with room for a larger cost. -/
structure Fits (p : Comparison.Budget) (l : ℕ+) (C₂ C₃ : ℝ) (z₀ : ℕ → Level) (n : ℕ) :
    Prop where
  grow : 1 + p.a ≤ l.val
  cost : rateCost l C₂ C₃ ≤ p.C
  volume : p.v = boxSize (z₀ n)
  last : p.large (z₀ n).coupling

variable (fit : Fits bgt l C₂ C₃ z₀ n)

include fit in
lemma Fits.two : 2 ≤ l.val := by
  have : (2:ℝ) ≤ l.val := by linarith only [bgt.growth,fit.grow]
  exact_mod_cast this

include seq fit

lemma Fits.grows (lt : i < n) :
    (1+bgt.a)*(z₀ (i+1)).coupling ≤ (z₀ i).coupling := by
  rw [(seq i lt).2.1]
  exact mul_le_mul_of_nonneg_right fit.grow (seq i lt).1.le

lemma Fits.large (hi : i ≤ n) : bgt.large (z₀ i).coupling := by
  induction hi using Nat.decreasingInduction with
  | self => exact fit.last
  | of_succ i lt ih =>
    have g := Fits.grows seq fit lt
    have h : (z₀ (i+1)).coupling ≤ (z₀ i).coupling := by
      nlinarith only [mul_nonneg bgt.ap.le ih.1.le,g]
    exact ⟨ih.1.trans_le h,ih.2.trans (mul_le_mul_of_nonneg_left h bgt.gap.le)⟩

include sharp in
lemma Fits.charge (k : ℤ) (lt : i < n) :
    |Real.log (mass book k i) - Real.log (mass book k (i+1))| ≤
      bgt.charge (z₀ (i+1)).coupling := by
  rw [log_mass,log_mass,add_sub_add_right_eq_sub]
  have h := (seq i lt).1
  have c := charged sharp lt h
  rw [invariant seq lt, ← fit.volume] at c
  exact c.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right fit.cost bgt.vol) h.le) (div_nonneg bgt.residual h.le))

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
