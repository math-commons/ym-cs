import CenterRayAngle
import HalfTurn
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

open YMCS.Ward.Link
namespace Triangle
abbrev Triple := Vec × Vec × Vec

def link (v : Triple) := curve v.1 1 * curve v.2.1 1 * (curve v.2.2 1)⁻¹
def chart (v : Triple) := Angular.get (link v)
def error (v : Triple) := chart v - (v.1 + v.2.1 - v.2.2)

lemma chart_id (v : Vec) : Angular.get (curve v 1) = v :=
  funext fun i => (extract v 1 i).trans (one_mul _)

lemma unit : link 0 = 1 := by simp [link,unit_curve]

lemma regular_link : LinkAt link 0 := by
  have c (f : Triple → Vec) (h : ContDiffAt ℝ ω f 0) :
      LinkAt (fun a => curve (f a) 1) 0 :=
    at_lift (M := fun _ => 1) (A := fun a _ => f a)
      (contDiffAt_pi.mpr fun _ => h) (0,0)
  exact ((c Prod.fst contDiffAt_fst).mul (c _ contDiffAt_snd.fst)).mul
    (c _ contDiffAt_snd.snd).rev

lemma regular : ContDiffAt ℝ ω error 0 := by
  have k : ContDiffAt ℝ ω chart 0 := by
    have p : FieldAt (M := fun _ => 1) (fun a _ => link a) 0 := fun _ => regular_link
    exact contDiffAt_pi.mp (p.coordinates (funext fun _ => unit)) (0,0)
  exact k.sub ((contDiffAt_fst.add contDiffAt_snd.fst).sub contDiffAt_snd.snd)

lemma zero_left (a : Vec) : error (a,0,0) = 0 := by
  simp [error,chart,link,unit_curve,chart_id]

lemma zero_mid (a : Vec) : error (0,a,0) = 0 := by
  simp [error,chart,link,unit_curve,chart_id]

lemma zero_right (a : Vec) : error (0,0,a) = 0 := by
  simp [error,chart,link,unit_curve,← opposite,chart_id]

lemma zero : fderiv ℝ error 0 = 0 := by
  have aux (v : Triple) (z : ∀ t : ℝ, error (t • v) = 0) :
      fderiv ℝ error 0 v = 0 := by
    have h : HasFDerivAt error (fderiv ℝ error 0) ((0:ℝ) • v) := by
      rw [zero_smul]
      exact (regular.differentiableAt (by simp)).hasFDerivAt
    have d : HasDerivAt (fun t : ℝ => error (t • v)) (0:Vec) 0 := by
      simp_rw [z]
      exact hasDerivAt_const _ _
    have p : HasDerivAt (fun t : ℝ => error (t • v)) (fderiv ℝ error 0 v) 0 := by
      exact HasFDerivAt.comp_hasDerivAt (l := error) (f := fun t : ℝ => t • v) 0 h (ray_linear v)
    exact p.unique d
  apply ContinuousLinearMap.ext
  intro v
  rw [show v = (v.1,0,0) + (0,v.2.1,0) + (0,0,v.2.2) by simp,
    map_add,map_add,aux _ (by simp [zero_left]),aux _ (by simp [zero_mid]),
    aux _ (by simp [zero_right])]
  simp

end Triangle

end
end YMCS.Torus.Vacuum.Slice.Continuation
