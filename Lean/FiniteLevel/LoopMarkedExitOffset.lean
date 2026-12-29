import LoopMarkedExitIdentified
/-!
# Transport charge absorbed by the same unmarked budget on every strict prefix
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


variable {d₃ H₃ : ℝ}

lemma charges
    (payoff : Tunable p₀ l (z₀ n).grid D₃ (rateCost l C₂ C₃)
      H₀ t₃ T₃ d₃ (z₀ n).coupling)
    (h : 0 ≤ (z₀ i).coupling) :
    compactPrice l C₂ C₃ H₃ z₀ n i + p₀.cap (z₀ i).coupling ≤
      (Real.log 8 + H₃ + fixedPart D₃ H₀ t₃) - (d₃/4)*(z₀ i).coupling := by
  have a : p₀.a ≤ (l.val:ℝ)-1 := by linarith only [payoff.growth]
  have x := div_le_div_of_nonneg_left p₀.cost p₀.ap a
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x p₀.vol) h
  have u := mul_nonneg (mul_nonneg (div_nonneg p₀.cost (p₀.ap.le.trans a)) p₀.vol)
    payoff.large.1.le
  have v : p₀.v = boxSize (z₀ n) := payoff.volume
  rw [compactPrice,transportPrice,← payoff.fee,← v,Comparison.Budget.cap,
    Comparison.Budget.fee,payoff.constant,payoff.decay,payoff.residual,mul_zero,zero_div]
  linarith only [c,u]

#print axioms charges

end
end YMCS.Torus.WilsonLoop.Marked.Ball.Door

