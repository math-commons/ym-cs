import ConditionedPart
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

abbrev Update (M N : Shape) :=
  LawIndex → YMCS.AnalyticHistory.Family M → Addition N

def output (g : Update M N) (x : Rows M) : Rows N :=
  fun i => (g i (x i)).rows

def constants (g : Update M N) (x : Rows M) : LawIndex → ℂ :=
  fun i => (g i (x i)).removed

def LowCost (h : 0 < r) (t b : ℝ) (H : Rows M) :=
  ∀ i, YMCS.AnalyticHistory.fits h (H i) b ∧
    ∃ D, Invariant D (t/2) (trimRows (H i))

def SmallStep (h : 0 < r) (t T₀ b : ℝ)
    (S : YMCS.AnalyticHistory.Map M N) (g : Update M N) :=
  Accessible S t ∧ ∀ x, (∀ i, RealStored h (t/2) T₀ (x i)) →
    ∃ H, LowCost h t b H ∧ ∀ᶠ u in 𝓝 (0 : AngleSlot N → ℝ),
      delta (constants g x) + discrepancy (output g x) u = discrepancy H u

theorem small_step {H₀ : YMCS.AnalyticHistory.Family M}
    (s : Accessible S t) (p : 0 < t) {g : Update (fine l M) M} (k : ℤ)
    (a : ∀ i, ∃ Y, Payment B t (leftLevel k i) (rightLevel k i) Y ∧
      HighPart h t T₀ b (H₀ + Y) (g i)) :
    SmallStep h t T₀ b S g := by
  refine ⟨s,?_⟩
  intro x ok
  choose Y f using a
  have one (i) : ∃ H, YMCS.AnalyticHistory.fits h H b ∧
      (∃ D, Invariant D (t/2) (trimRows H)) ∧
      ∀ u, Propagation.Box u →
        (g i (x i)).removed + sumAt (g i (x i)).rows u =
          sumAt (H₀ + Y i) u + sumAt H u := by
    obtain ⟨_,D,y⟩ := ok i
    exact (f i).2 (x i) (ok i).1.1 D y
  choose H y using one
  refine ⟨H,fun i => ⟨(y i).1,(y i).2.1⟩,?_⟩
  filter_upwards [stationary_contrast (H₀ := H₀) p k Y (fun i => (f i).1),
    Propagation.boxes] with u e hu
  have a : constants g x + (fun i => sumAt (output g x i) u) =
      (fun i => sumAt (H₀ + Y i) u) + (fun i => sumAt (H i) u) :=
    funext fun i => (y i).2.2 _ hu
  unfold discrepancy at e ⊢
  rw [← delta_add,a,delta_add,e,zero_add]

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
