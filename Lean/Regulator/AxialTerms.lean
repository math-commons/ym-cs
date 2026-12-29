import AxialMoment
import UniformAlignment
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

/-- The two moments can be increased to a common per-site slope. -/
def fixedPart (D H u : ℝ) := H + D/u*(9/2)
def gradient (D u T : ℝ) := D/u*T
def sizeCost (M : Shape) (D H u T S : ℝ) :=
  fixedPart D H u + gradient D u T * Forest.count M +
    T*Forest.count M + (D*S+H)

/-- The four numerical constraints that depend on B. -/
theorem room_at_top (l : ℕ+) (M : Shape) (d : 0 < d₃)
    (s : 0 < t₃) (D₃ D₄ L : ℝ) :
    ∀ᶠ B : ℝ in atTop, 1 ≤ B ∧ Real.log 2 ≤ d₃/4*B ∧
      D₃/(t₃*B^2) ≤ 1/2 ∧
      (D₄/(l.val-1) + L) * (Forest.count M/B^3) + d₃/4 ≤ d₃/2 := by
  have x : 0 < d₃/4 := by positivity
  have u : Tendsto (fun B : ℝ => D₃/(t₃*B^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop s)
  have v : Tendsto (fun B : ℝ => (D₄/(l.val-1) + L) * (Forest.count M/B^3)) atTop
      (𝓝 0) := by
    have z : Tendsto (fun B : ℝ => Forest.count M/B^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))
    simpa using z.const_mul (D₄/(l.val-1) + L)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (Real.log 2/(d₃/4)),
    u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),v.eventually (gt_mem_nhds x)]
    with B y k a h
  exact ⟨y,(div_le_iff₀' x).mp k,a.le,by linarith only [h]⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
