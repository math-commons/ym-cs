import AxialConstants
import AxialPay
import AxialCorePhase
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

variable {W₁ : Laws N} {X₀ : Laws M}

def Stop (p : Comparison.Budget) (M : Shape) (D₃ H₀ t₃ T₃ d₃ B S : ℝ) :=
  ∀ {Y : Laws M} {ζ : ℂ} {e : Forest.Local Y B p.v p.L p.K},
    Forest.Constants e S (sizeCost M D₃ H₀ t₃ T₃ S) (min (d₃/4) (t₃*S)) →
    Forest.Sector ζ Y S → Forest.Alignment p e ζ S

theorem can_stop (M : Shape) (hl : 2 ≤ l.val) (d : 0 < d₃)
    (s : 0 < t₃) (q : 0 ≤ T₃) (u : 0 ≤ D₃) (x : 0 ≤ D₄) (h : 0 ≤ H₀)
    (cap : 0 < S₀) :
    ∀ᶠ B in atTop, ∃ p, Tunable p l M D₃ D₄ H₀ t₃ T₃ d₃ B ∧
      Stop p M D₃ H₀ t₃ T₃ d₃ B S₀ := by
  have pos : 0 ≤ sizeCost M D₃ H₀ t₃ T₃ S₀ := by
    have := Forest.count_pos M
    unfold sizeCost fixedPart gradient
    positivity
  have lo : 0 < min (d₃/4) (t₃*S₀) := by positivity
  filter_upwards [tune_stop M hl d s q u x h,
    Forest.alignment_threshold (Forest.count M) pos lo cap] with B b f
  obtain ⟨p,g⟩ := b
  exact ⟨p,g,fun e y => f le_rfl g.large e y⟩

/-- Actual trace and unnormalized terminal mass. -/
def Absolute (W : Laws N) (Y : Laws M) (D₃ H₀ T₃ S B : ℝ) :=
  0 < ‖W.trace‖ ∧ Y.mass/4 ≤ ‖W.trace‖ ∧ ‖W.trace‖ ≤ 2*Y.mass ∧
  Real.log (W.scale Y/‖W.trace‖) ≤ Real.log 8 + momentPrice M B T₃ + (D₃*S + H₀)/B

include tuned in
theorem finish (stop : Stop p₀ M D₃ H₀ t₃ T₃ d₃ B₀ S₀)
    (g : Comparison.Grid p₀ W₁ X₀ Y₀ B₀)
    (h : Centered Y₀ B₀ D₃ H₀) (q : 0 ≤ T₃) (s : 0 < S₀)
    (u : Forest.Tubes Y₀ B₀ r₀ C₀ c₁ d₅ t₃) (v : Forest.Prices c₁ D₅)
    (slope : Forest.slope C₀ d₅ D₅ ≤ T₃)
    (sector : ∃ ζ, Forest.Sector ζ Y₀ S₀) :
    Absolute W₁ Y₀ D₃ H₀ T₃ S₀ B₀ := by
  obtain ⟨ζ,y⟩ := sector
  obtain ⟨e,f,b⟩ := stopping tuned h q s u v slope
  have a := stop f y
  have w := a.calibrate g
  have l := a.quarter g
  exact ⟨w.1,l.1,l.2,by linarith only [w.2,b]⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
