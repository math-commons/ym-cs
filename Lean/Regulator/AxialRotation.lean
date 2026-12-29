import AxialCancellation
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

lemma previous (old : Solved τ (fine l M) β C A) (c : SU) :
    Previous (l := l) (normalizedAction β A) (1 : Field (fine l M)) (fun _ => c) := by
  obtain ⟨s,p,r⟩ := (Slice.data old).2.2.2
  have u := ((at_displaced (l := l) (M := M) 1).eventually (near_small p))
  have v : Tendsto (rotate (N := fine l M) (fun _ => c)) (𝓝 1) (𝓝 1) := by
    have y : Continuous (rotate (N := fine l M) (fun _ => c)) := by unfold rotate; fun_prop
    have k := y.tendsto 1
    rw [fixed_constant] at k
    exact k
  filter_upwards [u,((v.comp (at_displaced 1)).eventually (near_small p))] with X x y
  exact congrArg (· / β) (r _ _ x y)

lemma rotated (old : Solved τ (fine l M) β C A)
    (W : Form (face B)) (c : SU) (X : Modes l M) (z : ℝ) :
    Slice.offset W z (fun i => Slice.high l M (fun _ => c) i (X i)) =
      Slice.change l M (fun _ => c) (Slice.offset W z X) := by
  have e := previous old c
  have k := fun W' : Form (Slice.bare l M τ (normalizedAction β A)
      (rotate (fun _ => c) (1:Field M)) (rotate (fun _ => c) 1)) =>
    Slice.offset_pair W W' e z X
  change ∀ W' : Form (Slice.bare l M τ (normalizedAction β A)
      (rotate (fun _ => c) (1:Field M)) (rotate (fun _ => c) 1)),
      Slice.offset W' z (fun i => Slice.high l M (fun _ => c) i (X i)) =
        Slice.change l M (fun _ => c) (Slice.offset W z X) at k
  rw [fixed_constant,fixed_constant] at k
  exact k W

lemma turn (old : Solved τ (fine l M) β C A) (a : frameAt B t V O)
    (i : Slot l M) (b : ℝ) (z : ℝ) :
    injection O z (b • -Scalar.basis i) =
      Slice.change l M (fun _ => Link.flip i.2) (injection O z (b • Scalar.basis i)) := by
  obtain ⟨W,rfl⟩ := a.1
  have h := rotated old W (Link.flip i.2) (Slice.wave (b • Scalar.basis i)) z
  rw [reverse_wave] at h
  exact h

lemma turn_field (old : Solved τ (fine l M) β C A) (a : frameAt B t V O)
    (i : Slot l M) (b z : ℝ) :
    shiftedField O z (b • -Scalar.basis i) = rotate (fun _ => Link.flip i.2)
      (shiftedField O z (b • Scalar.basis i)) := by
  rw [shiftedField,turn old a,shiftedField]
  have w := Slice.raw (l := l) (M := M) (U := 1) (fun _ => Link.flip i.2)
    (injection O z (b • Scalar.basis i)).ofLp
  rw [show expand l M (fun _ => Link.flip i.2) = (fun _ => Link.flip i.2) from rfl,
      fixed_constant] at w
  exact w

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
