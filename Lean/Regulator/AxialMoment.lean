import AxialPeriods
import TreeMoment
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

def momentPrice (M : Shape) (F T : ℝ) := T * Forest.count M + 9/2 * Real.log F

/-- Three scalar inequalities at the terminal inverse coupling B₀.
D₃ is the energy constant, H₀ a single period error, t₃ the
strength of the positive moment and T₃ its price per site. -/
structure Admissible (p : Comparison.Budget) (D₃ H₀ t₃ T₃ B₀ : ℝ) : Prop where
  low : 0 < B₀
  strength : 0 < t₃
  energy : 0 ≤ D₃
  residual : 0 ≤ H₀
  small : D₃/(t₃*B₀^2) ≤ 1/2
  slope : D₃/t₃*T₃ ≤ p.L
  room : (H₀+D₃/t₃*(9/2))/B₀ ≤ p.K

variable (a₀ : Admissible p₀ D₃ H₀ t₃ T₃ B₀)

include a₀

lemma Admissible.constant : 0 ≤ p₀.K := by
  have := a₀.low
  have := a₀.strength
  have := a₀.energy
  have := a₀.residual
  exact (show 0 ≤ (H₀+D₃/t₃*(9/2))/B₀ by positivity).trans a₀.room

lemma Admissible.exponent (h : B₀ ≤ F₀) : D₃/(t₃*F₀^2) ≤ 1/2 :=
  (div_le_div_of_nonneg_left a₀.energy (mul_pos a₀.strength (pow_pos a₀.low 2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a₀.low.le h 2) a₀.strength.le)).trans a₀.small

lemma Admissible.pays {J : ℝ} (j : J ≤ H₀) (h : B₀ ≤ F₀)
    (v : Forest.count M = p₀.v * F₀^3) :
    J/F₀ + D₃/(t₃*F₀^2)*momentPrice M F₀ T₃ ≤ p₀.K + p₀.L*p₀.v*F₀ := by
  have b := a₀.low
  have p := b.trans_le h
  have tq := a₀.strength
  have e := a₀.energy
  have k := a₀.residual
  have u := mul_le_mul_of_nonneg_right a₀.slope (mul_nonneg p₀.vol p.le)
  have t := (div_le_div_of_nonneg_left
    (show 0 ≤ H₀+D₃/t₃*(9/2) by positivity) b h).trans a₀.room
  have y := mul_le_mul_of_nonneg_left (Real.log_le_self p.le)
    (show 0 ≤ D₃/t₃*(9/2)/F₀^2 by positivity)
  rw [momentPrice,v]
  have m := div_le_div_of_nonneg_right j p.le
  have f : D₃/t₃*(9/2)/F₀^2*F₀ = D₃/t₃*(9/2)/F₀ := by field_simp
  rw [f] at y
  rw [add_div] at t
  calc
    _ = J/F₀ + D₃/t₃*T₃*(p₀.v*F₀) + D₃/t₃*(9/2)/F₀^2*Real.log F₀ := by
      field_simp
      ring
    _ ≤ _ := by linarith only [m,t,u,y]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
