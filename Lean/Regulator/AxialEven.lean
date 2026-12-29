import AxialRotation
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

open YMCS.RootCount YMCS.PhysicalRows

variable {U₁ U₂ : Array l M} {R₁ R₂ R₃ : JointSource l M}
  {T₂ : Parameters}

variable {R₄ : JointSource l M} {F : LawIndex → JointSource l M}

variable {O : Op l M} {N₁ N₂ : YMCS.AnalyticHistory.Family (fine l M)}
  {D' : Domain (fine l M)} {Y₁ : Rows (fine l M)}

lemma ray (x : Slot l M → ℝ) :
    Tendsto (fun b : ℝ => b • x) YMCS.Ward.line (𝓝 0) := by
  simpa using approach.smul (tendsto_const_nhds (x := x))

lemma neighbours (old : Solved τ (fine l M) β C A) (a : frameAt B t V O)
    (i : Slot l M) (D : Domain (fine l M)) (z : ℝ) :
    ∀ᶠ b in YMCS.Ward.line, Related D (t/2)
      (angle O t z (b • -Scalar.basis i)) (angle O t z (b • Scalar.basis i)) := by
  have g := (close O z).comp (ray (Scalar.basis i))
  have u := (tendsto_const_nhds (x := fun _ : Site (fine l M) => Link.flip i.2)).prodMk_nhds g
  filter_upwards [u.eventually (local_pairs D (t/2) _)] with b y
  rw [angle,turn_field old a]
  exact y

theorem reverse (old : Solved τ (fine l M) β C A) (a : frameAt B t V O)
    (h : Represents B O t z k j N₁ R₁) (v : Invariant D' (t/2) N₁) : even R₁ := by
  intro i
  filter_upwards [(ray (Scalar.basis i)).eventually (same_empty h),
    (ray (-Scalar.basis i)).eventually (same_empty h), neighbours old a i D' z]
    with b e u r
  have m : sumAt N₁ (angle O t z (b • -Scalar.basis i)) =
      sumAt N₁ (angle O t z (b • Scalar.basis i)) :=
    sum_congr rfl fun y _ => v _ _ r y
  rw [e,u,m]
  simp only [jac,ratio,turn old a,haar_pair,turn_field old a,determinant_rotated]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
