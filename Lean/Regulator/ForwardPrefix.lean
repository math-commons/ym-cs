import ForwardCommon
import ForwardSchedule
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


variable {a₀ : ℝ} {ha : 0 < a₀} {d₃ d₄ : ℝ}
variable (plan : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')

lemma recorded_level (h₀ : Recorded t c b k book i v J₁) : v = z₀ i := by
  obtain ⟨x,e,_⟩ := h₀
  exact congrArg Sigma.fst e

include plan in
lemma Schedule.level_eq : v = z₀ i := by
  cases plan with
  | start _ _ _ tag => exact recorded_level tag
  | next _ _ _ _ _ _ tag => exact recorded_level tag

include plan in
/-- The reduction uses only the reached levels of the actual chain.
The auxiliary cuts and the recorded centers need not be reconstructed. -/
theorem Schedule.forward
    (q₀ : CommonEntry l τ h ha D K R D₀ δ₀ J₀ ρ t c d₃ m₀ d₄)
    (reached : ∀ j ≤ i, Level.reached l τ h ha D K R D₀ δ₀ J₀ ρ t j (z₀ j))
    (cut : ∀ j < i, d₃ ≤ cuts j) (tall : Forest.Tall m₀ v.grid) :
    Schedule.admits d₄ d₄ plan := by
  induction plan with
  | start => trivial
  | @next i M β C A G F B I J T E W ε past e _ _ _ move tag ih =>
    change Forest.Tall m₀ M at tall
    have prev := reached i (by omega)
    have post := reached (i+1) le_rfl
    rw [← past.level_eq] at prev
    rw [← recorded_level tag] at post
    have old : Forest.Tall m₀ (fine l M) :=
      fun j => (tall j).trans (Nat.le_mul_of_pos_left _ l.property)
    exact ⟨ih (fun i hi => reached i (by omega)) (fun i hi => cut i (by omega)) old,
      q₀ (B := B) (F := F) prev post e (cut i (by omega)) tall move⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
