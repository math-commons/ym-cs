import RotationSlope
import UniformLinkBall
import PairVacuum
import CriticalValue
/-! The infinitesimal site gauge action in the normalized angular
chart. Both endpoints act, with opposite signs at zero. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

open YMCS.Variation Continuation
namespace Infinitesimal
open Assembly.Smoothing
variable {q : Site N → Axis → ℝ} {x : Vars N} (i : AngleSlot N)

def middle (e : Site N × Axis) : Vars N →L[ℝ] Triple :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y j => if j.1 = 1 then y (e,j.2) else 0
    map_add' := fun _ _ => by ext j; by_cases h : j.1 = 1 <;> simp [h]
    map_smul' := fun _ _ => by ext j; by_cases h : j.1 = 1 <;> simp [h] }

def ends (q : Site N → Axis → ℝ) (e : Site N × Axis) : Triple :=
  fun j => if j.1 = 0 then q e.1 j.2 else if j.1 = 2 then q (Torus.step e.1 e.2) j.2 else 0

def turn (k : Axis) (y : Triple) := Angular.get (product y) k

def generator (q : Site N → Axis → ℝ) (x : Vars N) : Vars N := fun i =>
  D₁ (turn i.2) (middle i.1 x) (ends q i.1)

def gradient (q : Site N → Axis → ℝ) : Vars N :=
  fun i => q i.1.1 i.2 - q (Torus.step i.1.1 i.1.2) i.2

lemma turn_reg (k : Axis) : ContDiffAt ℝ ω (turn k) 0 :=
  contDiffAt_pi.mp (Angular.get_at product_regular product_zero) k

lemma base (q : Site N → Axis → ℝ) : generator q 0 = gradient q := by
  funext i
  simp only [generator,map_zero]
  have r := der (turn_reg i.2)
  rw [← zero_smul ℝ (ends q i.1)] at r
  have e := r.comp_hasDerivAt 0 (ray_linear (ends q i.1))
  have a := hasDerivAt_pi.mp (get_ray (ends q i.1)) i.2
  have k := e.unique a
  rw [zero_smul] at k
  refine k.trans ?_
  simp [Smoothing.slope,gradient,part,ends]

lemma smooth_field (q : Site N → Axis → ℝ) :
    ContDiffAt ℝ ω (generator q) 0 := by
  apply contDiffAt_pi.mpr
  intro j
  have a := at_fixed (turn_reg j.2) (ends q j.1)
  rw [← (middle j.1).map_zero] at a
  exact a.comp 0 (middle j.1).contDiff.contDiffAt

lemma vacuum_slope (h : Solved τ N β C F) : D₁ (value β F) 0 = 0 := by
  have a (e : AngleSlot N) : D₁ (value β F) 0 (unit e) = 0 := by
    obtain ⟨_,g,_⟩ := Jet.to_second _ (expansion h (unit e)) (correct _ _ (spike_box e) h)
    rw [diag,iteratedFDeriv_succ_apply_right] at g
    change ((D₁ (value β F) 0 (unit e) / (↑(Nat.factorial 1) : ℝ) : ℝ) : ℂ) = 0 at g
    simpa using g
  apply ContinuousLinearMap.ext
  intro y
  rw [← split_inputs y,map_sum]
  simp [a]

end Infinitesimal

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
