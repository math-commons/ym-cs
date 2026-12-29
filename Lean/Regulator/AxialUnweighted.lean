import AxialReturn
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

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

variable {test' : RecordTest}
  (history : Schedule test' s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')
  (p₃ : 0 ≤ C₃)
  (a₀ : Admissible p₀ (Forest.Fold.responseCost C₃ r (t/2) μ) H₀ t₃ T₃ B₀)

include history a₀

theorem sure_check (rooms : Periods C₃ r t μ H₀ v.grid)
    (lo : B₀ ≤ v.coupling) (vol : p₀.v = boxSize v)
    (en : Energy C₃ r t μ i v J₁)
    (mom : 0 < i → Tilt (Laws.start N β₀ k) J₁
      (momentPrice v.grid v.coupling T₃) (energyWeight t₃ v.coupling)) :
    Nonempty (Checks (Laws.start N β₀ k) I₁ J₁ (Test.sure v.grid)
      (p₀.K + p₀.L*p₀.v*v.coupling) 0) := by
  have w := history.run.forget.realized.1.run
  have prob := (Test.sure v.grid).probability w.unrestricted (Laws.initial _ _ _)
    (Laws.actual_positive _ _ _)
  have fl := a₀.low.trans_le lo
  rcases Nat.eq_zero_or_pos i with hi|hi
  · subst i
    cases history with
    | start v e h _ =>
      subst N β₀
      exact ⟨Checks.bare (add_nonneg a₀.constant
        (mul_nonneg (mul_nonneg p₀.tilt p₀.vol) fl.le)) prob⟩
  obtain ⟨R,w,_,j⟩ := rooms
  exact ⟨⟨_,_,_,_,tilted en history.run.forget.identifies.2.2.1 fl a₀.strength w _,
    mom hi,prob,div_nonneg a₀.energy (mul_nonneg a₀.strength.le (sq_nonneg _)),
    a₀.exponent lo,a₀.pays j lo (counts fl vol)⟩⟩

theorem variation (rooms : Periods C₃ r t μ H₀ v.grid)
    (lo : B₀ ≤ v.coupling) (vol : p₀.v = boxSize v)
    (en : Energy C₃ r t μ i v J₁)
    (mom : 0 < i → Tilt (Laws.start N β₀ k) J₁
      (momentPrice v.grid v.coupling T₃) (energyWeight t₃ v.coupling)) :
    J₁.mass / (Laws.start N β₀ k).scale J₁ ≤
      Real.exp (p₀.K + p₀.L*p₀.v*v.coupling) := by
  obtain ⟨q⟩ := sure_check history a₀ rooms lo vol en mom
  have x := q.gain (Laws.initial _ _ _) (Laws.actual_positive _ _ _)
    history.run.forget.realized.1.run le_rfl
  simpa only [Test.sure,Test.variation,Laws.mass,mul_one,zero_div,sub_zero] using x

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
