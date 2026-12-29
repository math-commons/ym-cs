import AxialPayment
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

variable {I₂ J₂ : Laws (z₀ n).grid} {T₂ : Profile (z₀ n).grid}

def transportPrice (l : ℕ+) (C₂ C₃ : ℝ) (z : ℕ → Level) (n i : ℕ) :=
  rateCost l C₂ C₃ / (l.val-1) * boxSize (z n) *
    ((z i).coupling - (z n).coupling)

def report (l : ℕ+) (C₂ C₃ D H T S : ℝ) (z : ℕ → Level) (n i : ℕ) :=
  Real.log 8 + momentPrice (z n).grid (z n).coupling T + (D*S+H)/(z n).coupling +
    transportPrice l C₂ C₃ z n i

/-- Simultaneous mass calibration on the chosen reference torus. -/
def Return (l : ℕ+) (C₂ C₃ D H T S : ℝ) (u : Ledger z₀) (k : ℤ)
    (n : ℕ) (J : Laws (z₀ n).grid) :=
  Absolute (original z₀ k) J D H T S (z₀ n).coupling ∧
  ∀ i ≤ n, Real.log (mass u k i / ‖(original z₀ k).trace‖) ≤
    report l C₂ C₃ D H T S z₀ n i

theorem upstream (seq : ∀ i < n, RowStep l (z₀ i) (z₀ (i+1)))
    (sharp : Sharp l book C₂ C₃ n) (hl : 2 ≤ l.val)
    (onGrid : OnLedger (z₀ n) book k n I₂ J₂)
    (a₀ : Absolute (original z₀ k) J₂ D₃ H₀ T₃ S₀ (z₀ n).coupling) :
    Return l C₂ C₃ D₃ H₀ T₃ S₀ book k n J₂ := by
  refine ⟨a₀,fun i hi => ?_⟩
  have t := a₀.2.2.2
  rw [Laws.scale,onGrid.2] at t
  change Real.log (mass book k n / ‖(original z₀ k).trace‖) ≤ _ at t
  have r := (le_abs_self _).trans (comparison seq sharp k hl hi le_rfl)
  rw [Real.log_div (mass_pos ..).ne' (mass_pos ..).ne'] at r
  rw [Real.log_div (mass_pos ..).ne' a₀.1.ne'] at t
  rw [report,transportPrice,Real.log_div (mass_pos ..).ne' a₀.1.ne']
  linarith only [t,r]

theorem report_event {Y : Laws (z₀ i).grid} {X : Laws (z₀ i).grid}
    {f : Test (z₀ i).grid} {θ₁ u₁ T₄ : ℝ} {y₁ : Field (z₀ i).grid → ℝ}
    (cal : Return l C₂ C₃ D₃ H₀ T₃ S₀ book k n J₂) (hi : i ≤ n)
    (g : OnLedger (z₀ i) book k i X Y)
    (shape : LocalTilt Y f u₁ θ₁ y₁) (m : Tilt (original z₀ k) Y T₄ y₁)
    (p : 0 ≤ θ₁) (e : θ₁ ≤ 1) :
    f.variation Y / ‖YMCS.Torus.Z (z₀ 0).grid (z₀ 0).coupling k‖ ≤
      Real.exp (report l C₂ C₃ D₃ H₀ T₃ S₀ z₀ n i + (u₁+θ₁*T₄)) *
        (f.product (original z₀ k) X)^((1-θ₁)/2) := by
  apply shape.transfer (Laws.actual_positive _ _ _) g.1.run (Laws.initial _ _ _)
    m p e cal.1.1
  rw [Laws.scale,g.2]
  exact add_le_add_left (cal.2 _ hi) _

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
