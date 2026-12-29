import ContrastSize
import LedgerLoss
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

variable {z₀ : ℕ → Level} {i : ℕ} {a : ℝ} {book : Ledger z₀}
  {C₂ C₃ : ℝ}

/-- Both the scalar increment and the centered loss of the physical densities.
The prices precede all volumes, depths and cuts. -/
theorem physical_contrast {s₁ s₂ : Scale l 1 1}
    {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
    (p : 0 < a) (ad : a < d) (hd : d < 1)
    (r : Realization s₁ s₂ R K t a d q τ L₀ T₀ C₂ C₃ k n z₀ W cuts) :
    ∃ (u : Ledger z₀) (X : ∀ i, YMCS.AnalyticHistory.Family (z₀ i).grid),
      u.W = W ∧ u.Balanced s₂ t L₀ T₀ n ∧ Priced u s₂.disk.data.pos t C₂ C₃ n ∧
      (∀ j < n, |u.offset (j+1) - u.offset j| ≤
        Axial.rateCost l C₂ C₃ * Fintype.card (Site (z₀ (j+1)).grid) / (z₀ (j+1)).coupling^2) ∧
      ∀ i ≤ n, RealStored s₂.disk.data.pos (t/2) (C₃/(z₀ i).coupling) (X i) ∧
        u.offset i ≤ 0 ∧ ∃ I J T, RecordedRun (Recorded t a d k u) s₁ s₂ R K t a τ cuts
          (z₀ 0).grid (z₀ 0).coupling k i (z₀ i) I J T ∧
          J.loss 1 = u.offset i ∧
          ∀ v, ‖v‖ ≤ a → J.loss (expPoint t v) - J.loss 1 = (sumAt (X i) v).re := by
  obtain ⟨u,e,b,c,sharp,o⟩ := r
  have cost := c
  obtain ⟨H,X,_,_,_,m⟩ := cost
  refine ⟨u,X,e,b,c,fun i hi => (sharp i hi).1,?_⟩
  intro i hi
  have z := Ledger.nonpositive b hi p ad (o i hi)
  rw [← u.offset_eq] at z
  obtain ⟨I,J,T,run,_,good,_,_,_,exp⟩ := o i hi
  refine ⟨(m i hi).1,z,I,J,T,run,identity_loss b hi exp ad good p.le,fun v hv => ?_⟩
  exact (centered_loss b hi exp ad good p.le v hv).trans
    ((m i hi).2 v (hv.trans_lt (ad.trans hd)))

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
