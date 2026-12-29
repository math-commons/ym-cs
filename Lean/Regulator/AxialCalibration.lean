import AxialReference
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

include seq sharp

/-- Source witnesses in the coarse-to-fine indexing of Calibration.Box.
The trace reference is common to all the recorded levels. -/
theorem sources (k : ℤ) (j : ℕ) (hj : j < n) :
    SourceRows.Step
      (Real.log (mass book k (n-(j+1))) - Real.log (mass book k (n-j)))
      (z₀ (n-j)).coupling (boxSize (z₀ n)) (rateCost l C₂ C₃) := by
  have e : n-j = n-(j+1)+1 := by omega
  have h : n-(j+1) < n := by omega
  rw [log_mass,log_mass,add_sub_add_right_eq_sub,e,← invariant seq h]
  exact (sharp _ h).2

theorem comparison (k : ℤ) (hl : 2 ≤ l.val) (ij : i ≤ j₀) (hj : j₀ ≤ n) :
    |Real.log (mass book k i / mass book k j₀)| ≤
      rateCost l C₂ C₃ / (l.val-1) * boxSize (z₀ n) *
        ((z₀ i).coupling - (z₀ j₀).coupling) := by
  rw [Real.log_div (mass_pos ..).ne' (mass_pos ..).ne',log_mass,log_mass,
    add_sub_add_right_eq_sub]
  exact increments seq hl sharp ij hj

lemma transfer (k : ℤ) (hl : 2 ≤ l.val) (ij : i ≤ j₀) (hj : j₀ ≤ n) :
    mass book k i ≤ mass book k j₀ * Real.exp
      (rateCost l C₂ C₃ / (l.val-1) * boxSize (z₀ n) *
        ((z₀ i).coupling - (z₀ j₀).coupling)) := by
  rw [mul_comm, ← div_le_iff₀ (mass_pos ..), ← Real.log_le_iff_le_exp (div_pos (mass_pos ..)
    (mass_pos ..))]
  exact (le_abs_self _).trans (comparison seq sharp k hl ij hj)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
