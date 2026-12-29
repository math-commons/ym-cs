import AxialSplit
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

variable [LinearOrder (Free l M)]
open YMCS.OutputRow

def val (G : JointSource l M) (b : ℝ) (x : Slot l M → ℝ) :=
  ∑ i, (↑(b^surplus i):ℂ)⁻¹ * evaluateReal (G i) (Sum.elim x 0)

omit [LinearOrder (Free l M)] in
lemma val_eq (F : JointSource l M) (hx : Propagation.Box x) :
    val F b x = evaluateSource F b 0 x zero_box hx := by
  have k := joint_equality 0 x zero_box hx
  unfold TwoFields.point at k
  simp only [val,evaluateSource,TwoFields.exponentAt,k,eval_eq _ _ (both _ x zero_box hx)]

def base (s : Scale l m H) (P : Parameters) (F : JointSource l M) (X : Modes l M) :=
  (val F P.t (sample s P X) - val F 0 (sample s P X)).re

def change (s : Scale l m H) (P : Parameters) (F : JointSource l M) (X : Modes l M) :=
  val F 0 (sample s P X)

def expansion (a : Tuning s D T₁) (c : Setup T₁ T₂ q) (p : 0 ≤ D)
    (h₁ : Anchored s D (cut R₁)) (h₂ : Anchored s D (cut R₂)) (e : even R₂) :
    SourceRows.Expansion (Free l M) Colour.Triple T₂ (base s T₁ R₁) (change s T₁ R₂) q := by
  have m := mix_bound h₁ h₂
  have d : YMCS.PhysicalRows.Data (vertices s (mix (cut R₁) (cut R₂))) T₁ T₂ flag q :=
    ⟨c,vertex_row _ _ m a,flagged _ _⟩
  have k (X : Modes l M) := (common_read (U₁ := cut R₁) (U₂ := cut R₂) s T₁ X).trans
    (all_modes a (mix_bound h₁ (vacant p)) X)
  have w : YMCS.PhysicalRows.common (vertices s (mix (cut R₁) (cut R₂))) T₁ flag =
      base s T₁ R₁ := by
    funext X
    rw [YMCS.PhysicalRows.common,k,pole_only,base,val_eq _ (boxed a X),val_eq _ (boxed a X),
      evaluation,evaluation]
  have f : changePart (vertices s (mix (cut R₁) (cut R₂))) T₁ flag = change s T₁ R₂ := by
    funext X
    have y := (recombine d.bound flag X).trans (all_modes a m X)
    rw [k,separate_mix (remove h₂ e)] at y
    rw [changePart,add_left_cancel y,change,val_eq _ (boxed a X),evaluation]
  rw [← w,← f]
  exact d.phys

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
