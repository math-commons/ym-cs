import AxialTilt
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

variable (p₃ : 0 ≤ C₃) (prices : book.Balanced s₂ t L₀ T₀ n)
    (π : Priced book s₂.disk.data.pos t C₂ C₃ n)
    (res : Reserve t a b c r s₂ ε) (ad : a < d) (hd : d < 1)
    (pos : ∀ j ≤ n, 0 < (z₀ j).coupling)

include p₃ prices π res ad hd pos in
theorem energy_induction (hi : i ≤ n)
    (plan : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')
    (e : Schedule.every (Localized t a b d k book) plan) :
    Schedule.every (Energy C₃ r t s₂.r) plan := by
  have now (i : ℕ) (hi : i ≤ n) {v : Level} {I J : Laws v.grid} {T : Profile v.grid}
      (path : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts N β₀ k i v I J T)
      (y : Localized t a b d k book i v J) :
      Energy C₃ r t s₂.r i v J := by
    have w : 0 < v.coupling := by rw [fixes_tag path.run.tested]; exact pos _ hi
    exact record_energy p₃ w prices π res ad hd hi path.run.forget.identifies.2.1 y
  induction plan with
  | start v a h w => exact now 0 hi (.start v a h w) e
  | next past y z w u m tag ih =>
    exact ⟨ih (Nat.le_of_succ_le hi) e.1,now _ hi (.next past y z w u m tag) e.2⟩

/-- A pointwise estimate on the live support of *every* test. -/
theorem tilted (h : Energy C₃ r t μ i v J₁) (g : J₁.good) (w : 0 < v.coupling)
    (c₀ : 0 < c) (h₀ : roomier v.grid m₀) (f : Test v.grid) :
    LocalTilt J₁ f (Forest.Fold.surcharge C₃ r (t/2) μ v.grid m₀ / v.coupling)
      (Forest.Fold.responseCost C₃ r (t/2) μ / (c*v.coupling^2)) (energyWeight c v.coupling) :=
  (h _ h₀).tilt g w c₀ f

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
