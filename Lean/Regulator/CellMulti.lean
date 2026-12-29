import CellAny
import CellResult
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


open Forest (Faces)
def Envelope (l : ℕ+) (τ : ℝ) (k : ℤ) (m : ℕ) (α A : ℝ) :=
  ∀ᶠ B : ℝ in atTop, 1 ≤ B ∧
    ∀ n : ℕ, ∀ {N M : Shape} {W : Laws N} {X Y : Laws M} {r ρ : ℝ},
      Forest.ForwardHistory l τ r ρ k n B W X Y → Tall (2*m) M →
      ∀ s : ℝ, 0 ≤ s → Faces W X s (α*s*B - A - 11*Real.log B)

theorem varying {f : Family S₀ m'} (v : 58 ≤ m'.val)
    (hl : 32 ≤ l.val) (ht : 0 < τ) (c : Comparisons f) :
    ∃ A : ℝ, 0 ≤ A ∧ Envelope l τ k m'.val (Forest.goodRate S₀.t₀ τ S₀.r₀) A := by
  obtain ⟨D,y⟩ := Forest.prices S₀.low
  obtain ⟨K,o⟩ := c
  have z : ∀ᶠ B : ℝ in atTop, ∀ n, ∀ r ≤ S₀.r₀,
      Forest.TwoSamples l τ r r k m'.val n B S₀.C S₀.c₀ S₀.t₀ (count (doubled m')) K := by
    filter_upwards [o,eventually_ge_atTop S₀.B] with B b g
    intro n r p
    let q := f B g n
    have i : Forest.Coupling.Full m'.val q.full.last := by
      rw [q.cube]
      exact fun _ => rfl
    have j : Forest.Coupling.Half m'.val q.half.last := by
      rw [q.slab]
      intro d
      simp only [halved]
      split <;> rfl
    obtain ⟨u,w⟩ := (b g n).1
    exact Forest.lowered (by omega) v (zero_le_one.trans (S₀.large.trans g)) q.full q.half
      i j q.ratio (congrArg Forest.count q.cube).le u w p
  obtain ⟨A,a,h⟩ := Forest.flexible_rounds hl S₀.power ht (Forest.count_ge _) y S₀.cost z
  refine ⟨A,a,?_⟩
  filter_upwards [h] with B e
  refine ⟨e.1,?_⟩
  intro n N M W X Y r ρ u w
  exact Forest.recover S₀.small a e.1 e.2 u w

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
