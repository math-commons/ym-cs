import AxialAnalytic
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

variable [LinearOrder (Free l M)]
open YMCS.SourceRows YMCS.SourceMoment

def locked (s : Scale l m H) (D : ℝ) (F : JointSource l M) :=
  TwoFields.Anchors s (TwoFields.corners l M) D F

lemma integral (r : TwoFields.Coarse.Ready s D T₁) (d : locked s D R₂)
    (c : Setup T₁ T₂ q) (e : equality R₁ R₂ T₁.t) :
    YMCS.SourceMoment.Z (Conditioned.product volume (T₂.δ/T₂.t)) (base s T₁ R₁) (change s T₁ R₂) =
      wholeMix s R₂ T₁ 0 := by
  rw [c.size,c.step,mix_eq d r zero_box,mixIntegral,
    TwoFields.Coarse.read s _ _ d r (Conversion.coord (unitPoint 0 zero_box))
      (fun _ => (unitPoint (0 : AngleSlot M → ℝ) zero_box).le _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  refine (everywhere e (interior r.toTuning X)).trans ?_
  rw [response_eq zero_box (boxed r.toTuning X)]
  rfl

theorem four (r : TwoFields.Coarse.Ready s D T₁) (p : 0 ≤ D) (c : Setup T₁ T₂ q)
    (d : ∀ i, locked s D (F i)) (h : locked s D R₄)
    (e : ∀ i, equality (F .signed) (F i) T₁.t)
    (v : ∀ i, even (F i)) (w : even R₄) (g : balanced F R₄ q)
    (ha : 0 < α) (hb : 0 < β) (eq : q = α*β) :
    SourceRows.Step (-(Real.log ‖wholeMix s (F .signed) T₁ 0‖ -
      (Real.log ‖wholeMix s (F .empty) T₁ 0‖ + Real.log ‖wholeMix s (F .paired) T₁ 0‖)/2))
      β (Fintype.card (Site M)/β^3) (oneStepCost l α) := by
  subst q
  have b := restriction (d .signed)
  let j (i) := expansion r.toTuning c p b (restriction (d i)) (v i)
  let t := expansion r.toTuning c p b (restriction h) w
  refine .integral volume triple_dim T₂ α (multiplicity l) ha _ _ _ _ _
    (j .signed) (j .empty) (j .paired) t
    (fun X => balance_all g (interior r.toTuning X)) ?_ ?_ ?_
  · rw [Comparison.count,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
  · rw [oneStepCost,div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]
  · dsimp only
    rw [abs_neg,integral r (d .signed) c (e .signed),integral r (d .empty) c (e .empty),
      integral r (d .paired) c (e .paired)]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
