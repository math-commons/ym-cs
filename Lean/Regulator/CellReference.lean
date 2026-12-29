import CellResult
import HistoryTrace
import CellStrict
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

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated


open Smoothing.MatrixData Criterion VacuumDensity Inputs

/-- A signed reference estimate on every sufficiently roomy grid of
bounded aspect ratio. The threshold on β is chosen after the grid,
before the number of integrations. -/
def SignedReference (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ p : Setup l τ k, ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    count M ≤ P*(j:ℝ)^3 → ∀ᶠ β : ℝ in atTop, ∀ n : ℕ,
      let Z := Torus.Z (inputGrid l n M) (β*l.val^n) k
      Z = ↑Z.re ∧ 0 < Z.re ∧
      ∃ (v : Level) (I J : Laws v.grid) (T : Profile v.grid)
        (z : ℕ → Level) (u : Ledger z),
      v.grid = M ∧ v.coupling = β ∧
      Nonempty (Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
        (fun _ => p.ε) (inputGrid l n M) (β*l.val^n) k n v I J T) ∧
      J.mass/4 ≤ Z.re ∧ Z.re ≤ 2*J.mass ∧ J.mass / Z.re ≤ 4

theorem Unrestricted.reference (d : Unrestricted l τ k) : SignedReference l τ k := by
  obtain ⟨p,a⟩ := d
  let m : ℕ+ := ⟨p.m+58,by omega⟩
  have t := (a m (by unfold m; simp) (by unfold m; simp)).2
  refine ⟨p,?_⟩
  intro P
  filter_upwards [t P] with j g M b c
  filter_upwards [(g M b c).trace,eventually_ge_atTop (0:ℝ)] with β e v n
  obtain ⟨_,x,I,J,T,z,u,r,y,w,f,h⟩ := e n
  have s : 0 ≤ β*l.val^n := by positivity
  obtain ⟨l₀,p₀⟩ := Torus.strict_trace (inputGrid l n M) s k
  refine ⟨l₀,p₀,x,I,J,T,z,u,r,y,w,?_⟩
  have eq : ‖Torus.Z (inputGrid l n M) (β*l.val^n) k‖ =
      (Torus.Z (inputGrid l n M) (β*l.val^n) k).re := by
    conv_lhs => rw [l₀,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p₀]
  rw [eq] at f h
  exact ⟨f,h,(div_le_iff₀ p₀).mpr (by linarith only [f])⟩
end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
