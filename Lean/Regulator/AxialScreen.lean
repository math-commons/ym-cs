import AxialSelection
import FoldStored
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

lemma enter_iff {V : Field M} :
    Reenters t b V ↔ ∃ g : Frames M, rotate g V ∈ patch M t b := by
  constructor
  · rintro ⟨_,u,g,rfl⟩
    exact ⟨g,u⟩
  · rintro ⟨g,u⟩
    exact ⟨_,u,g,rfl⟩

lemma rotate_both (g f : Frames M) (V : Field M) :
    rotate g (rotate f V) = rotate (g*f) V := by
  funext i
  simp [rotate,mul_assoc]

lemma neutral (V : Field M) : rotate 1 V = V := by ext; simp [rotate]

lemma enter_rot (g : Frames M) (V : Field M) :
    Reenters t b (rotate g V) ↔ Reenters t b V := by
  rw [enter_iff,enter_iff]
  simp_rw [rotate_both]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,h⟩
  rintro ⟨f,h⟩
  exact ⟨f*g⁻¹,by simpa using h⟩

lemma enters {V : Field M} (w : V ∈ patch M t b) : Reenters t b V :=
  ⟨V,w,1,(neutral _).symm⟩

theorem enter_compact (M : Shape) (t b : ℝ) :
    IsCompact {V : Field M | Reenters t b V} := by
  have e : {V : Field M | Reenters t b V} = Function.uncurry rotate ''
      ((Set.univ : Set (Frames M)) ×ˢ patch M t b) := by
    ext V
    constructor
    · intro h
      obtain ⟨g,k⟩ := enter_iff.mp h
      exact ⟨(g⁻¹,rotate g V),⟨Set.mem_univ _,k⟩,by
        change rotate g⁻¹ (rotate g V) = V
        rw [rotate_both,inv_mul_cancel,neutral]⟩
    rintro ⟨⟨g,U⟩,⟨_,k⟩,rfl⟩
    exact (enter_rot g U).mpr (enters k)
  rw [e]
  apply (isCompact_univ.prod (exp_compact M t b)).image
  unfold Function.uncurry rotate
  fun_prop

/-- Restrict only the output of the existing window to the saturated closed patch. -/
def restrictTo (D : Comparison.Window l M) (t b : ℝ) : Comparison.Window l M where
  region := D.region ∩ Prod.snd ⁻¹' {V | Reenters t b V}
  borel := D.borel.inter ((enter_compact M t b).measurableSet.preimage measurable_snd)
  frames g _ V h := and_congr (D.frames g _ _ h) (enter_rot g V)

variable {D' : Comparison.Window l M} {U₀ : Field M}

lemma same_fiber (w : U₀ ∈ patch M t b) :
    (restrictTo D' t b).fiber U₀ = D'.fiber U₀ :=
  Set.ext fun _ => ⟨fun j => j.1,fun j => ⟨j,enters w⟩⟩

lemma absent {s : ℝ} (h : 0 ≤ s) (V : Field M) (m : ¬Reenters t b V) :
    (J.out (restrictTo D' t b).cut h).a V = 0 := by
  change (restrictTo D' t b).cut.applyK s J.a V = 0
  have n (X) : (restrictTo D' t b).cut.accept X V = 0 := by
    simp only [Comparison.Window.cut,restrictTo,Set.indicator]
    split
    next w => exact (m w.2).elim
    rfl
  simp [Comparison.Cut.applyK,Comparison.Cut.K,n]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
