import SignedIteration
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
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

variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : Grid l s₁.disk.data.pos t k L₀) (p : 0 ≤ T₀)
open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {a C₁ : ℝ} {w₀ : ℕ}


/-- Conditional physical theorem. The width and row bounds in
SignedIteration are independent of the number of integrations.
The full integral of I and the compactly retained density J are
distinct components of the conclusion. -/
theorem depth_independent (ht : 0 < τ) (p : 0 ≤ D) :
    ∃ L : ℝ, ∀ l : ℕ+, L < l.val →
      (∃ μ, 0 < μ ∧ FaceTest l τ μ D) →
      Uniform l τ 3 → Uniform l τ 4 → ∀ k : ℤ, SignedIteration l τ k := by
  obtain ⟨_,L,_,f⟩ := three_physical_inputs ht p
  exact ⟨L,fun l e h a b => signed_iteration (f l e h a b)⟩

theorem depth_from_remainders {s T : ℝ} (ht : 0 < τ) (hs : 0 < s) (hT : 0 < T) :
    ∃ L : ℝ, ∀ l : ℕ+, L < l.val → Frequency.RemainderTest l τ s T →
      Uniform l τ 3 → Uniform l τ 4 → ∀ k : ℤ, SignedIteration l τ k := by
  obtain ⟨_,L,_,f⟩ := physical_remainders ht hs hT
  exact ⟨L,fun l e h a b => signed_iteration (f l e h a b)⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
