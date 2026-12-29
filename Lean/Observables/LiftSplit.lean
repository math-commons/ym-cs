import LiftEval

/-!
# Removing exactly the stationary evaluation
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

lemma joint_live {J : Type} (s : Scale l m₁ H₁) (ε : ℝ) (X : Modes l M)
    (v : J → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hx : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1) (D : TwoFields.Mixed l M J) :
    BoundMarks.value s ε X v D =
      evaluate (TwoFields.point (highArgument (scaleHigh s) ε X) v hx hv) D -
      evaluate (TwoFields.point (0 : Slot l M → ℝ) v (by simp) hv) D := by
  let x := highArgument (scaleHigh s) ε X
  rw [TwoFields.point,TwoFields.point,← TwoFields.read_strip _ _ hx hv]
  let T := fun a : TwoFields.Key l M J =>
    Occurrence.power (TwoFields.combined x v) a * entry a (TwoFields.strip 0 D)
  have sub : Function.support T ⊆ Set.range (Subtype.val : BoundMarks.Live l M J → _) := by
    intro i hi
    by_cases g : 0 < deg (TwoFields.high i)
    · exact ⟨⟨i,g⟩,rfl⟩
    exact False.elim (hi (by simp [T,TwoFields.strip_coeff,g]))
  change _ = ∑' a, T a
  rw [← Function.Injective.tsum_eq Subtype.val_injective sub]
  apply tsum_congr
  intro a
  unfold T
  rw [TwoFields.strip_coeff,if_pos a.property]
  rfl

theorem ReadsLift.split (lift : ReadsLift s₂ E t b ε δ L) (he : 0 < ε) (hd : 0 < δ)
    (a : FieldSeries t b φ F) (inv : ∀ g U, φ (rotate g U) = φ U)
    (hu : ‖u‖ ≤ b) (W : CoreForm E t u)
    {X : Modes l M} (hx : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    BoundMarks.value s₂ ε X (fun j => (u j:ℂ)) (subst F L) =
      φ (Comparison.displaced W ε X) - φ (E.center (expPoint t u)) := by
  obtain ⟨h,k,v⟩ := lift.read a inv hu W hx
  obtain ⟨h₀,k₀,v₀⟩ := lift.read a inv hu W (Gibbs.origin _ (div_pos hd he).le)
  rw [joint_live _ _ _ _ k h,v]
  have z : highArgument (scaleHigh s₂) ε (0:Modes l M) = 0 := by
    ext i
    simp [highArgument]
  simp only [z] at v₀
  rw [Comparison.displaced,offset_zero] at v₀
  erw [still] at v₀
  rw [v₀]

#print axioms joint_live
#print axioms ReadsLift.split

end YMCS.Torus.Vacuum.Slice.Continuation
