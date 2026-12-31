import ParityWilsonBox
import ParityWilsonPath
/-!
# The measured phase is the Wilson logarithm on the high path near zero

This identity uses the true whitened high modes, with the temperature
inside the displacement. No source choice or box restriction is needed.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M)

def highField : Fields (fine s.l s.M) := filled (Slice.offset T s.ε X)

lemma high_path (t : ℝ) :
    Comparison.displaced T s.ε (t • X) = Wilson.path (highField T X) t := by
  have e : Slice.offset T s.ε (t • X) = t • Slice.offset T s.ε X := by
    rw [Slice.offset,Slice.offset,WithLp.toLp_smul,map_smul,smul_comm t s.ε]
  have u : s.E.center (expPoint s.p.t 0) = 1 := by rw [exp_zero,center_one]
  rw [Comparison.displaced,e]
  exact (congrArg (fun V => Slice.displace s.l s.M V (t • Slice.offset T s.ε X).ofLp)
    u).trans (Wilson.path_displace _ _)

lemma det_path (t : ℝ) :
    detAt s T (t • X) = determinant 1 (Wilson.path (highField T X) t) := by
  simp only [detAt,high_path,determinant,if_neg (by decide : ¬ (1:ℤ) < 0),
    Int.natAbs_one,pow_one]

lemma measured_path :
    ∀ᶠ t in 𝓝 (0:ℝ), measured s T (t • X) =
      turn (Wilson.ratio (Wilson.coordinates (highField T X) t)) := by
  have a := det_path T X 0
  rw [zero_smul,Wilson.path_origin] at a
  filter_upwards [Wilson.path_lift (highField T X)] with t h
  rw [measured,det_path,a,Wilson.ratio,h]
  unfold turn
  rw [map_div₀,div_div_div_comm]

theorem observed_path :
    ∀ᶠ t in 𝓝 (0:ℝ), observed s T (t • X) =
      Wilson.phase (Wilson.coordinates (highField T X) t) := by
  let A := highField T X
  let r := fun t => Wilson.ratio (Wilson.coordinates A t)
  have z : r 0 = 1 := by simp only [r,Wilson.coordinates_zero,Wilson.ratio_zero]
  have c : ContinuousAt r 0 := by
    have h : ContinuousAt Wilson.ratio (Wilson.coordinates A 0) := by
      rw [Wilson.coordinates_zero]; exact Wilson.ratio_smooth.continuousAt
    exact h.comp (Wilson.coordinates_smooth A).continuousAt
  have l : Tendsto (fun t => Complex.log (r t)) (𝓝 0) (𝓝 0) := by
    have e : Tendsto r (𝓝 0) (𝓝 1) := z ▸ c.tendsto
    simpa only [Complex.log_one,Function.comp_def] using (continuousAt_clog
      Complex.one_mem_slitPlane).tendsto.comp e
  filter_upwards [measured_path T X,c.eventually_ne (by rw [z];exact one_ne_zero),
    l.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))] with t h a b
  rw [observed,h]
  change (turn (r t)).arg / 2 = (Complex.log (r t)).im
  rw [← Complex.exp_log a,turn_exp]
  rw [Complex.exp_log a]
  exact read_arg b.le

#print axioms high_path
#print axioms det_path
#print axioms measured_path
#print axioms observed_path
end YMCS.Torus.ParityClover.Bare
end
