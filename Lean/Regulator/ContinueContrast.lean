import LossTerms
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

def combine (Y : Rows M) := contrast (Y .signed) (Y .empty) (Y .paired)

lemma contrast_real (Y : Rows M) (hu : Propagation.Box u) :
    discrepancy Y u = (sumAt (combine Y) u).re :=
  (contrast_sum (Y .signed) (Y .empty) (Y .paired) hu).symm

lemma real_total (X : YMCS.AnalyticHistory.Family M) (p : ‖u‖ < 1) :
    ContDiffAt ℝ ω (fun v => (sumAt X v).re) u := by
  refine (Complex.reCLM.contDiff.contDiffAt.comp u (regular_total X p)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds p)] with v h
  exact congrArg Complex.re (sum_read X (unit_box h.le))

theorem continue_contrast (X : Rows M) (Y : YMCS.AnalyticHistory.Family M)
    (c : ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), discrepancy X u = (sumAt Y u).re)
    (p : ‖u‖ < 1) : discrepancy X u = (sumAt Y u).re := by
  rw [contrast_real X (unit_box p.le)]
  refine continue_real (u := fun x => (sumAt (combine X) x).re)
    (v := fun x => (sumAt Y x).re) zero_lt_one
    (fun _ h => real_total _ h) (fun _ h => real_total _ h) ?_ p
  filter_upwards [c,Propagation.boxes] with v w h
  exact (contrast_real _ h).symm.trans w

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
