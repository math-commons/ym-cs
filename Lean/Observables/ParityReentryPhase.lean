import ParityReentryReal
import LocalJetInsertion
/-!
# The second-step phase is measured on the actual signed partition function
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0)
open Bare Response
variable {a : PairStep.Inherited s} (v : Resolution a)
open Sparse
variable {N : Shape}

def phaseQuotient (D : Field N → ℂ) (A : Fields N) (t : ℝ) :=
  (turn (D (Wilson.path A t)) / turn (D 1)).arg / 2

def logVariation (D : Field N → ℂ) (A : Fields N) (t : ℝ) :=
  (phaseQuotient D A t + phaseQuotient D A (-t)) / 2 / t^2

def ReentryData (D : Field N → ℂ) (f : Fin 2 → Field N → ℂ) (g : Field N → ℂ)
    (A : Fields N) (H XY HX HY HXY : ℝ) : Prop :=
  (∀ᶠ t : ℝ in 𝓝 0, D (Wilson.path A t) ≠ 0) ∧
  Tendsto (logVariation D A) (𝓝[≠] 0) (𝓝 H) ∧
  (∀ i : Fin 2, Tendsto (fun t => (Probe.second (fun r => f i (Wilson.path A r)) t).im)
      (𝓝[>] 0) (𝓝 (![HX,HY] i))) ∧
  Tendsto (Probe.second (fun t => g (Wilson.path A t)))
    (𝓝[>] 0) (𝓝 ((XY:ℂ) + (HXY:ℂ)*Complex.I))

variable (Y : Modes s.l s.M)
include v

theorem density_near : ∀ᶠ t : ℝ in 𝓝 0, s.laws.a (Wilson.path (highField T Y) t) ≠ 0 := by
  filter_upwards [shrink_box Y (div_pos s.p.room.scale s.pos)] with t e
  rw [← high_path]
  exact (relative_eq v T _ e).1

theorem phase_limit :
    Tendsto (logVariation s.laws.a (highField T Y)) (𝓝[≠] 0)
      (𝓝 (law_colourForm s T Y)) := by
  have u (t : ℝ) : phaseQuotient s.laws.a (highField T Y) t = angle s T (t • Y) := by
    rw [phaseQuotient,angle,relative,value,value,high_path]
    have w := high_path T Y 0
    rw [zero_smul,Wilson.path_origin] at w
    rw [w]
  have e : logVariation s.laws.a (highField T Y) = Sparse.trial (angle s T) Y := by
    funext t
    rw [logVariation,u,u,neg_smul,Sparse.trial]
  rw [e]
  apply rescale_trial Y _ (inv_pos.mpr (stretch_pos Y))
  have b : (stretch Y)⁻¹ • Y ∈ Gibbs.box (Free s.l s.M) (v.P.δ / v.P.t) := by
    rw [v.width,v.temp]
    exact stretch_box (contains_unit v) Y
  rw [← colour_scale,← law_colour_read v T _ b,Flow.kernel_eq v T _ b]
  exact box_variation v T _ b

#print axioms density_near
#print axioms phase_limit
end YMCS.Torus.ParityClover.Flow
end
