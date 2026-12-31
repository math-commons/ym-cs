import ParityReferenceError
import JetLawTrace
/-!
# Identity of the first phase fields in all Gaussian directions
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

lemma colour_scale (t : ℝ) (X : Modes s.l s.M) :
    law_colourForm s T (t • X) = t^2 * law_colourForm s T X := by
  simp only [law_colourForm,mul_sum,Pi.smul_apply,WithLp.ofLp_smul,smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  ring

include v in
theorem initial_phase (b : s.laws = Laws.start _ s.β 1) (X : Modes s.l s.M) :
    law_colourForm s T X = Wilson.quadratic _ (highField T X) := by
  let t := (stretch X)⁻¹
  have x : t • X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t) := by
    rw [v.width,v.temp]
    exact stretch_box (contains_unit v) X
  have e : law_colourForm s T (t • X) = Wilson.quadratic _ (highField T (t • X)) := by
    rw [← law_colour_read v T _ x,Flow.kernel_eq v T _ x,source_quadratic T _ v b x]
  rw [colour_scale,form_unique T (pairCore v),Bare.high_scale,Grid.scale_quadratic] at e
  rw [form_unique T (pairCore v)]
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero (stretch_pos X).ne')) e

lemma constant_probe (f : s.InputField) (h : ∀ U V, f U = f V) (X : Modes s.l s.M) :
    coefficient s T f X = 0 := by
  have z : Probe.second (s.explore T f X) = fun _ => 0 := by
    funext t
    have u (b : ℝ) : s.explore T f X b = f 1 := h _ _
    rw [Probe.second,u,u,u]
    ring
  rw [coefficient,z]
  exact tendsto_const_nhds.limUnder_eq

#print axioms initial_phase
#print axioms constant_probe
end YMCS.Torus.ParityClover.Flow
end
