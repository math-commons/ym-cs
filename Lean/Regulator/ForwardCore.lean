import ForwardTerminal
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

variable {C₀ c₀ t₀ P₀ γ r₀ ρ₀ : ℝ}
variable (plan : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')

/-- Reference estimate with deterministic per-window tests instead
of unknown probabilities, following two bounded reference calculations. -/
def FacesAt (s₁ s₂ : Scale l 1 1) (R K t a b c r d τ L T C₂ C₃ : ℝ) (k : ℤ)
    (n : ℕ) (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))) (cuts : ℕ → ℝ)
    (H r₀ ρ₀ C₀ c₀ t₀ D : ℝ) :=
  ∃ (u : Ledger z) (I J : Laws (z n).grid) (T' : Profile (z n).grid)
    (plan : Schedule (Recorded t c b k u) s₁ s₂ R K t c τ cuts
      (z 0).grid (z 0).coupling k n (z n) I J T'),
    u.W = W ∧ u.Balanced s₂ t L T n ∧
    Priced u s₂.disk.data.pos t C₂ C₃ n ∧ Sharp l u C₂ C₃ n ∧
    Schedule.every (Localized t a b d k u) plan ∧
    Schedule.every (Energy C₃ r t s₂.r) plan ∧
    (∀ i ≤ n, ∃ X Y, OnLedger (z i) u k i X Y ∧ Energy C₃ r t s₂.r i (z i) Y) ∧
    (Schedule.admits r₀ ρ₀ plan → Schedule.every (BallTest C₀ c₀ t₀) plan →
      CapReturn l C₂ C₃ H u k n J ∧
      ∀ j < n, ∃ X Y, OnLedger (z j) u k j X Y ∧ Energy C₃ r t s₂.r j (z j) Y ∧
        Y.mass / ‖(original z k).trace‖ ≤
          Real.exp (compactPrice l C₂ C₃ H z n j + (fixedPart (Forest.Fold.responseCost C₃ r (t/2) s₂.r) (1/8) t₀ +
              gradient (Forest.Fold.responseCost C₃ r (t/2) s₂.r) t₀ (Forest.slope C₀ 0 D) *
                boxSize (z n) * (z j).coupling)))

variable {W : ∀ j, Sub (z₀ j) (z₀ (j+1))} {d₁ S₀ : ℝ}

theorem forward_core {s₁ s₂ : Scale l 1 1}
    (hl : 2 ≤ l.val) (ht : 0 < τ) (hr : 0 ≤ r₀) (q : 0 < t₀)
    (p : Forest.Prices c₀ D)
    (step : ∀ B ≥ B₀, Forest.ReturnRange l τ r₀ ρ₀ k m₀ P₀ γ B)
    (above : B₀ ≤ (z₀ n).coupling) (tall : Forest.Tall m₀ (z₀ n).grid)
    (size : boxSize (z₀ n) ≤ P₀)
    (stop : LastReady (z₀ n).grid k C₀ D t₀ S₀ d₁ (z₀ n).coupling)
    (data : CoreAt s₁ s₂ R K t a b c r d τ L₀ T₀ C₂ C₃ k n z₀ W cuts H d₁
      (Forest.rejectionRate l γ) t₀ (Forest.slope C₀ 0 D) (1/8) S₀) :
    FacesAt s₁ s₂ R K t a b c r d τ L₀ T₀ C₂ C₃ k n z₀ W cuts H r₀ ρ₀ C₀ c₀ t₀ D := by
  obtain ⟨u,I,J,F,w,link,bal,price,sharp,loc,e,h,get⟩ := data
  refine ⟨u,I,J,F,w,link,bal,price,sharp,loc,e,h,fun f g => ?_⟩
  exact get (w.evidence hl ht hr p step above tall size f g) (w.terminal p q stop g)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
