import AxialTerminalBudget
import TerminalRatio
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

open Forest (ph ph_mul ph_positive norm_ph ph_log ph_exp align aligned direction Sector)
open scoped ComplexOrder
variable {S₀ γ : ℝ}

variable {D₄ d₃ A₃ d₄ : ℝ}

variable {r₀ C₀ c₁ d₅ D₅ : ℝ} {Y₀ : Laws M}
variable (tuned : Tunable p₀ l M D₃ D₄ H₀ t₃ T₃ d₃ B₀)

include tuned in
theorem stopping (h : Centered Y₀ B₀ D₃ H₀) (q : 0 ≤ T₃) (s : 0 < S₀)
    (u : Forest.Tubes Y₀ B₀ r₀ C₀ c₁ d₅ t₃) (v : Forest.Prices c₁ D₅)
    (slope : Forest.slope C₀ d₅ D₅ ≤ T₃) :
    ∃ e : Forest.Local Y₀ B₀ p₀.v p₀.L p₀.K,
      Forest.Constants e S₀ (sizeCost M D₃ H₀ t₃ T₃ S₀) (min (d₃/4) (t₃*S₀)) ∧
      e.penalty S₀ ≤ momentPrice M B₀ T₃ + (D₃*S₀ + H₀)/B₀ := by
  have z := tuned.admissible
  have x := z.low
  have y := z.strength
  have g := z.energy
  have k := z.constant
  have n := z.residual
  have c := Forest.count_pos M
  have b := p₀.tilt
  have a := mul_le_mul_of_nonneg_left slope (div_nonneg g y.le)
  have f := mul_le_mul_of_nonneg_right slope c.le
  have r : Forest.count M = p₀.v*B₀^3 := by
    rw [tuned.volume,div_mul_cancel₀ _ (pow_ne_zero _ x.ne')]
  let e : Forest.Local Y₀ B₀ p₀.v p₀.L p₀.K :=
    ⟨r₀,C₀,c₁,d₅,t₃,D₅,D₃,H₀,u,v,h,r,y,g,z.small,a.trans z.slope,tuned.constant.ge⟩
  refine ⟨e,⟨k,?_,?_,?_,?_,min_le_right _ _⟩,?_⟩
  · rw [sizeCost,← tuned.constant,← tuned.slope,tuned.residual]
    linarith only [mul_nonneg b c.le,mul_nonneg q c.le,mul_nonneg g s.le,n]
  · rw [sizeCost,← tuned.constant,← tuned.slope]
    linarith only [mul_nonneg q c.le,mul_nonneg g s.le,n]
  · change Forest.slope C₀ d₅ D₅ * Forest.count M + |D₃*S₀+H₀| ≤ _
    rw [abs_of_nonneg (by positivity),sizeCost,← tuned.constant,← tuned.slope]
    linarith only [f,k,mul_nonneg b c.le]
  · rw [tuned.decay]; exact min_le_left _ _
  · change Forest.treePrice M B₀ C₀ d₅ D₅ + (D₃*S₀ + H₀)/B₀ ≤ _
    exact add_le_add_left (add_le_add_left f _) _

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
