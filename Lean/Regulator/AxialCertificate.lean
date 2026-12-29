import AxialAdvance
import TorusMass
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

/-- Log price to go from the terminal calibration to any earlier grid. -/
def referencePrice (l : ℕ+) (C₂ C₃ : ℝ) (z : ℕ → Level) (n i : ℕ) :=
  Real.log (11/7) + rateCost l C₂ C₃ / (l.val-1) * boxSize (z n) *
    ((z i).coupling - (z n).coupling)

structure Calibrated (l : ℕ+) (C₂ C₃ : ℝ) (book : Ledger z₀) (k : ℤ) (n : ℕ) :
    Prop where
  nonzero : 0 < ‖(original z₀ k).trace‖
  limit : ∀ i ≤ n, Real.log (mass book k i / ‖(original z₀ k).trace‖) ≤
    referencePrice l C₂ C₃ z₀ n i

lemma calibrate {I J : Laws (z₀ n).grid} {T' : Profile (z₀ n).grid}
    (prices : book.Balanced s₂ t L₀ T₀ n)
    (seq : ∀ i < n, RowStep l (z₀ i) (z₀ (i+1)))
    (sharp : Sharp l book C₂ C₃ n) (ha : 0 < a) (ad : a < d)
    (plan : Schedule (Recorded t a d k book) s₁ s₂ R K t a τ cuts
      (z₀ 0).grid (z₀ 0).coupling k n (z₀ n) I J T')
    (fit : Fits bgt l C₂ C₃ z₀ n) (h : Schedule.ready bgt plan)
    (terminal : Terminal bgt (original z₀ k) I J (z₀ n).coupling) :
    Calibrated l C₂ C₃ book k n := by
  have g := propagate seq sharp prices ha ad plan fit le_rfl h
  obtain ⟨u,v⟩ := terminal.calibrate g
  rw [read_mass prices le_rfl ha.le ad plan.run] at v
  have f := Real.log_le_log (div_pos (mass_pos ..) u) ((div_le_iff₀ u).mpr v)
  refine ⟨u,fun i hi => ?_⟩
  have r := (le_abs_self _).trans (comparison seq sharp k fit.two hi le_rfl)
  rw [Real.log_div (mass_pos ..).ne' (mass_pos ..).ne'] at r
  rw [Real.log_div (mass_pos ..).ne' u.ne'] at f
  rw [referencePrice,Real.log_div (mass_pos ..).ne' u.ne']
  linarith only [r,f]

theorem trace_eq (z : ℕ → Level) (k : ℤ) :
    (original z k).trace = YMCS.Torus.Z (z 0).grid (z 0).coupling k := rfl

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
