import CapPayment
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


variable {I₂ J₂ : Laws (z₀ n).grid}

def compactPrice (l : ℕ+) (C₂ C₃ H : ℝ) (z : ℕ → Level) (n i : ℕ) :=
  Real.log 8 + H + transportPrice l C₂ C₃ z n i

def CapReturn (l : ℕ+) (C₂ C₃ H : ℝ) (u : Ledger z₀) (k : ℤ)
    (n : ℕ) (J : Laws (z₀ n).grid) :=
  Paid (original z₀ k) J H ∧
  ∀ i ≤ n, Real.log (mass u k i / ‖(original z₀ k).trace‖) ≤
    compactPrice l C₂ C₃ H z₀ n i

theorem upstream_constant (seq : ∀ i < n, RowStep l (z₀ i) (z₀ (i+1)))
    (sharp : Sharp l book C₂ C₃ n) (hl : 2 ≤ l.val)
    (onGrid : OnLedger (z₀ n) book k n I₂ J₂)
    (a₀ : Paid (original z₀ k) J₂ H) :
    CapReturn l C₂ C₃ H book k n J₂ := by
  refine ⟨a₀,fun i hi => ?_⟩
  have t := a₀.2.2.2
  rw [Laws.scale,onGrid.2] at t
  change Real.log (mass book k n / ‖(original z₀ k).trace‖) ≤ _ at t
  have r := (le_abs_self _).trans (comparison seq sharp k hl hi le_rfl)
  rw [Real.log_div (mass_pos ..).ne' (mass_pos ..).ne'] at r
  rw [Real.log_div (mass_pos ..).ne' a₀.1.ne'] at t
  rw [compactPrice,transportPrice,Real.log_div (mass_pos ..).ne' a₀.1.ne']
  linarith only [t,r]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
