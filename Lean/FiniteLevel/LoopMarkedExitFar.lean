import LoopMarkedExitTuned
/-!
# Actual exceptional variation from the two terminal positive tails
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


open Forest (far)

lemma far_price (Z : Laws M) (S : ℝ) :
    Slot.PairSum.badMass {V | S < YMCS.Torus.energy V} Z.a = (far M S).variation Z := by
  have e : MeasurableSet {V : Field M | S < YMCS.Torus.energy V} :=
    measurableSet_lt measurable_const energy_continuous.measurable
  rw [Slot.PairSum.badMass,← integral_indicator e,Test.variation]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  by_cases h : S < YMCS.Torus.energy V <;> simp [far,Test.restrict,Test.sure,Set.indicator,h]

include plan in
theorem terminal_ratio {d₁ S₀ : ℝ} (hi : 0 < i)
    (a₀ : Admissible p₀ (Forest.Fold.responseCost C₃ r (t/2) μ) H₀ t₀
      (Forest.slope C₀ 0 D) v.coupling)
    (vol : p₀.v = boxSize v)
    (periods : Periods C₃ r t μ H₀ v.grid)
    (en : Energy C₃ r t μ i v J₁)
    (p : Forest.Prices c₀ D)
    (last : LastReady v.grid k C₀ D t₀ S₀ d₁ v.coupling) (cost : 0 ≤ d₁)
    (e : Schedule.every (BallTest C₀ c₀ t₀) plan) :
    Slot.PairSum.badMass {V | S₀ < YMCS.Torus.energy V} J₁.a /
      (Laws.start N β₀ k).scale J₁ ≤
      Real.exp (p₀.K + p₀.L*p₀.v*v.coupling - d₁/2) := by
  rw [far_price]
  have g := plan.run.forget.realized.1
  have w := Laws.actual_positive N β₀ k
  have m := ((plan.ball_pair e hi).moments p last.1 g.run (Laws.initial _ _ _) w).mixture
  have h := plan.terminal p a₀.strength last e
  obtain ⟨u,y,_,q⟩ := periods
  have a := Combined.Axial.tilted en plan.run.forget.identifies.2.2.1 a₀.low a₀.strength y (far _ S₀)
  exact YMCS.Calibration.bound (a.event w plan.run.forget.identifies.2.2.1 m h
    (div_nonneg a₀.energy (mul_nonneg a₀.strength.le (sq_nonneg _))) a₀.small
    (a₀.pays q le_rfl (counts a₀.low vol)) le_rfl) cost

#print axioms far_price
#print axioms terminal_ratio

end
end YMCS.Torus.WilsonLoop.Marked.Ball.Door

