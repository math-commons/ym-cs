import MoveCoordinates

/-!
# Exact pullback of a gauge-invariant field
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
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

open YMCS.Marked.Analytic YMCS.Ward

open YMCS.Torus.Vacuum.Slice (AngleSlot)
variable {φ : Field (fine l M) → ℂ} {F : Series (AngleSlot (fine l M))}
    {b₀ : ℝ}

def FieldSeries (t b : ℝ) (φ : Field M → ℂ) (F : Series (AngleSlot M)) :=
  ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ b → ∀ h : ∀ i, |u i| ≤ 1,
    evaluate (unitPoint u h) F = φ (expPoint t u)

def siteCost (s : ℝ) (hs : 0 ≤ s) (x : Site M) :=
  w (locate ∘ AnalyticHistory.tail) hs {locate x}

theorem ReadsLift.pay (lift : ReadsLift s₂ E t b ε δ L) (x : Site (fine l M))
    (F : Series (AngleSlot (fine l M))) :
    cost (BoundMarks.toll s₂ (TwoFields.corners l M) x) (subst F L) ≤
      cost (siteCost s₂.r s₂.disk.data.pos.le x) F := by
  have a := AbsoluteComposition.move (TwoFields.mark (TwoFields.corners l M)) s₂.disk.data.pos.le
    (locate ∘ AnalyticHistory.tail) s₂.disk.data.pos.le {locate x} id F L (fun _ _ => le_rfl) lift.accepts
  rw [Set.image_id] at a
  exact a

set_option maxHeartbeats 850000 in
theorem ReadsLift.read (lift : ReadsLift s₂ E t b ε δ L)
    (a : FieldSeries t b φ F) (inv : ∀ g U, φ (rotate g U) = φ U)
    (hu : ‖u‖ ≤ b) (W : CoreForm E t u)
    {X : Modes l M} (hx : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    let w := highArgument (scaleHigh s₂) ε X
    ∃ h : ∀ i, |w i| ≤ 1, ∃ z : ∀ j, ‖(u j:ℂ)‖ ≤ 1,
      evaluate (TwoFields.point w (fun j => (u j:ℂ)) h z) (subst F L) =
        φ (Comparison.displaced W ε X) := by
  obtain ⟨e,v,y,⟨g,eq⟩,r⟩ := lift.motion u hu W X hx
  have d := unit_box (hu.trans lift.room.le)
  have k := unit_box (e.trans lift.room.le)
  have j := unit_box (y.trans lift.room.le)
  let w := highArgument (scaleHigh s₂) ε X
  have hu' (i) : ‖(u i:ℂ)‖ ≤ 1 := by simpa using d i
  refine ⟨k,hu',?_⟩
  rw [← inv g,← eq,← a v y j]
  apply AbsoluteComposition.eval (TwoFields.mark (TwoFields.corners l M))
    s₂.disk.data.pos.le Set.univ (locate ∘ AnalyticHistory.tail) F L
    (fun _ => Set.mem_univ _) lift.accepts
  intro i
  have h : ∀ i, |Sum.elim w u i| ≤ 1 := by
    rintro (j|j)
    · exact k j
    · exact d j
  have z : TwoFields.point w (fun j => (u j:ℂ)) k hu' = unitPoint _ h := by
    unfold TwoFields.point unitPoint
    congr 1
    funext x
    cases x <;> rfl
  rw [z,r,unitPoint,Occurrence.point]

#print axioms ReadsLift.pay
#print axioms ReadsLift.read

end YMCS.Torus.Vacuum.Slice.Continuation
