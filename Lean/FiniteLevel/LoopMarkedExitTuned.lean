import LoopMarkedExitOffset
/-!
# All clipped failure prices at one quarter of the unrestricted positive-law rate
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Door
open YMCS.Torus.Vacuum Slice Slice.Continuation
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

open Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

open Combined.Axial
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


variable {J₂ : Laws (z₀ n).grid}
  (path : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts
    (z₀ 0).grid (z₀ 0).coupling k i v I₁ J₁ T')
  (p₃ : 0 ≤ C₃)
  (prices : book.Balanced s₂ t L₀ T₀ n) (hc : 0 < c) (cb : c < b)
  {d₃ H₃ : ℝ}
  (payoff : Tunable p₀ l (z₀ n).grid (Forest.Fold.responseCost C₃ r (t/2) s₂.r)
    (rateCost l C₂ C₃) H₀ t₃ T₃ d₃ (z₀ n).coupling)
  (cal : CapReturn l C₂ C₃ H₃ book k n J₂)

def allowance (s : Scale l m H) (C₃ r t H₀ t₃ H₃ : ℝ) :=
  Real.exp (Real.log 8 + H₃ + fixedPart (Forest.Fold.responseCost C₃ r (t/2) s.r) H₀ t₃)

include path p₃ prices hc cb payoff cal in
theorem scheduled (hi : i ≤ n) (h : (z₀ n).coupling ≤ v.coupling)
    (vol : boxSize (z₀ n) = boxSize v)
    (periods : Periods C₃ r t s₂.r H₀ v.grid)
    (energy : Schedule.every (Energy C₃ r t s₂.r) path)
    (p : ∀ j < n, 0 ≤ (z₀ j).coupling)
    (pos : ClippedTails d₃ t₃ T₃ path) :
    AllFailures (allowance s₂ C₃ r t H₀ t₃ H₃ * ‖(original z₀ k).trace‖) (d₃/4) path := by
  rw [← payoff.rare] at pos
  have v₀ : p₀.v = boxSize (z₀ n) := payoff.volume
  exact failure_bound path p₃ payoff.admissible prices hc cb cal.1.1 cal.2
    (fun j y => charges payoff (p j y)) hi h (v₀.trans vol) periods energy pos

#print axioms allowance
#print axioms scheduled

end
end YMCS.Torus.WilsonLoop.Marked.Ball.Door

