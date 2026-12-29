import AxialReport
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

/-- The laws and the schedule are selected before any tail or terminal
hypotheses. The endpoint uses the full original complex trace. -/
theorem selection {s₁ s₂ : Scale l 1 1} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
    (ha : 0 < a) (ad : a < d)
    (r : Realization s₁ s₂ R K t a d q τ L₀ T₀ C₂ C₃ k n z₀ W cuts) :
    ∃ (u : Ledger z₀) (I J : Laws (z₀ n).grid) (T : Profile (z₀ n).grid)
      (plan : Schedule (Recorded t a d k u) s₁ s₂ R K t a τ cuts
        (z₀ 0).grid (z₀ 0).coupling k n (z₀ n) I J T),
      u.W = W ∧ u.Balanced s₂ t L₀ T₀ n ∧ Priced u s₂.disk.data.pos t C₂ C₃ n ∧
      Sharp l u C₂ C₃ n ∧
      (∀ i ≤ n, PhysicalAt s₁ s₂ R K t a d q τ cuts k i u) ∧
      (∀ i ≤ n, ∃ X Y, OnLedger (z₀ i) u k i X Y) ∧
      ∀ p, Fits p l C₂ C₃ z₀ n → Schedule.ready p plan →
        Comparison.Grid p (original z₀ k) I J (z₀ n).coupling ∧
        (Terminal p (original z₀ k) I J (z₀ n).coupling → Calibrated l C₂ C₃ u k n) := by
  obtain ⟨u,h,b,π,g,f⟩ := r
  obtain ⟨X,Y,T,m,_⟩ := f n le_rfl
  obtain ⟨plan⟩ := Schedule.select m
  refine ⟨u,X,Y,T,plan,h,b,π,g,f,fun i hi => reports b hi ha ad (f i hi),?_⟩
  intro p fit paid
  exact ⟨propagate (steps f) g b ha ad plan fit le_rfl paid,
    calibrate b (steps f) g ha ad plan fit paid⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
