import AxialCertificate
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

abbrev OnLedger (v : Level) (book : Ledger z₀) (k : ℤ) (i : ℕ)
    (I J : Laws v.grid) :=
  Physical (original z₀ k) I J ∧ J.loss 1 = book.offset i

lemma reports (prices : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (ha : 0 < a) (ad : a < d) (h : PhysicalAt s₁ s₂ R K t a d q τ cuts k i book) :
    ∃ I J, OnLedger (z₀ i) book k i I J := by
  obtain ⟨I,J,_,r,_⟩ := h
  exact ⟨I,J,r.forget.realized.1,read_loss prices hi ha.le ad r⟩

variable {f : Test v.grid} {θ₁ u₁ T₂ : ℝ} {y₁ : Field v.grid → ℝ}
  (cal : Calibrated l C₂ C₃ book k n) (hi : i ≤ n)
  (report : OnLedger v book k i I₁ J₁)

include cal hi report

lemma log_estimate :
    Real.log ((original z₀ k).scale J₁ / ‖(original z₀ k).trace‖) ≤
      referencePrice l C₂ C₃ z₀ n i := by
  rw [Laws.scale,report.2]
  exact cal.limit i hi

theorem event (shape : LocalTilt J₁ f u₁ θ₁ y₁)
    (m : Tilt (original z₀ k) J₁ T₂ y₁) (p : 0 ≤ θ₁) (e : θ₁ ≤ 1) :
    f.variation J₁ / ‖YMCS.Torus.Z (z₀ 0).grid (z₀ 0).coupling k‖ ≤
      Real.exp (referencePrice l C₂ C₃ z₀ n i + (u₁+θ₁*T₂)) *
        (f.product (original z₀ k) I₁)^((1-θ₁)/2) :=
  shape.transfer (Laws.actual_positive _ _ _) report.1.run (Laws.initial _ _ _) m p e
    cal.nonzero (add_le_add_left (log_estimate cal hi report) _)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
