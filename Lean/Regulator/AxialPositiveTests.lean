import AxialMoment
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

variable (plan : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')
  {f : Test v.grid}

/-- Only data on the two positive laws. No moment is charged
on the bare grid. -/
def Evidence (d : ℝ) (t₃ T₃ : ℝ) (W : Laws N)
    (i : ℕ) {M : Shape} (I J : Laws M) (F : ℝ) (f : Test M) :=
  f.rare W I (d*F) ∧
  (0 < i → Tilt W J (momentPrice M F T₃) (energyWeight t₃ F))

def Schedule.tails (d : ℝ) (t₃ T₃ : ℝ) :
    ∀ {i v I₁ J₁ T'}, Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T' → Prop
  | _,_,_,_,_,.start .. => True
  | _,_,_,_,_,.next (n := i) (β := β) (I := I) (J := J) (W₀ := W) past _ _ _ h _ _ =>
    Schedule.tails d t₃ T₃ past ∧
      Evidence d t₃ T₃ (Laws.start N β₀ k) i I J β (W.cut.fail h)

include plan in
theorem positives (a₀ : Admissible p₀ (Forest.Fold.responseCost C₃ r (t/2) μ) H₀ t₃ T₃ B₀)
    (rooms : Periods C₃ r t μ H₀ v.grid)
    (lo : B₀ ≤ v.coupling) (vol : Forest.count v.grid = p₀.v * v.coupling^3)
    (en : Energy C₃ r t μ i v J₁)
    (m : Evidence p₀.d t₃ T₃ (Laws.start N β₀ k) i I₁ J₁ v.coupling f) :
    Nonempty (Checks (Laws.start N β₀ k) I₁ J₁ f
      (p₀.K + p₀.L*p₀.v*v.coupling) (p₀.d*v.coupling)) := by
  have fl := a₀.low.trans_le lo
  rcases Nat.eq_zero_or_pos i with hi|hi
  · subst i
    cases plan with
    | start v e h _ =>
      subst N β₀
      exact ⟨Checks.bare (add_nonneg a₀.constant
        (mul_nonneg (mul_nonneg p₀.tilt p₀.vol) fl.le)) m.1⟩
  obtain ⟨R,w,_,j⟩ := rooms
  exact ⟨⟨_,_,_,_,tilted en plan.run.forget.identifies.2.2.1 fl a₀.strength w f,m.2 hi,
    m.1,div_nonneg a₀.energy (mul_nonneg a₀.strength.le (sq_nonneg _)),
    a₀.exponent lo,a₀.pays j lo vol⟩⟩

theorem from_tubes {M : Shape} {W : Laws N} {I J : Laws M}
    {r₀ T d c D : ℝ} (u : Forest.Tubes J F₀ r₀ T c d t₃)
    (k : Forest.Prices c D) (h : Physical W I J)
    (a : W.Regular) (b : W.good) (e : W.positive) :
    Tilt W J (momentPrice M F₀ (Forest.slope T d D)) (energyWeight t₃ F₀) :=
  u.moment k h a b e

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
