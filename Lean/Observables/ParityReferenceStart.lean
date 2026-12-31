import ParityReferenceLead
import ParityHighGrowth
/-!
# Starting the real reference comparison with the physical clover
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}

lemma symmetric_second (f : ℝ → ℂ) (t : ℝ) :
    Probe.second (fun u => ((f u).re:ℂ)) t = ((Probe.second f t).re:ℂ) := by
  rw [Probe.second,Probe.second,show 2*(t:ℂ)^2 = ((2*t^2:ℝ):ℂ) by push_cast; rfl,
    Complex.div_ofReal_re,Complex.sub_re,Complex.add_re,Complex.mul_re]
  simp

lemma quadratic_clover (x : Site N) (e : Label) :
    QuadraticPart (fun A => Clover.leading A x e) := by
  intro A B
  let X := leafMap x e.val.1
  let Y := leafMap x e.val.2
  have c (Z : Fields N) : Clover.leading Z x e = ∑ i, X i Z * Y i Z := rfl
  simp only [c,map_add,map_sub,map_zero,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma zero_clover (x : Site N) (e : Label) : Clover.leading 0 x e = 0 := by
  simpa using leading_scale x e 0 0

theorem clover_lead (a β d : ℝ) (m : ℕ+) (x : Site N) (e : Label) :
    ReferenceLead (evenPart (Bare.field a β 1 m d e x))
      (fun A => Clover.leading A x e) (Bare.multiplier a β d) := by
  refine ⟨quadratic_clover x e,?_⟩
  intro V A h
  rw [zero_clover,sub_zero]
  have k : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
      (continuous_neg : Continuous (fun t : ℝ => -t)).tendsto 0),
      by filter_upwards [self_mem_nhdsWithin] with t e; exact neg_ne_zero.mpr e⟩
  have f := Clover.Y_limit h β x e
  have z := ((f.add (f.comp k)).div_const 2).const_mul (((d:ℂ) / (a:ℂ))^3)
  have eq : ((d:ℂ)/(a:ℂ))^3 *
      ((β * (Clover.leading A x e:ℂ) + β * (Clover.leading A x e:ℂ)) / 2) =
        ((Bare.multiplier a β d * Clover.leading A x e:ℝ):ℂ) := by
    rw [Bare.multiplier]
    push_cast
    ring
  rw [eq] at z
  have b : Tendsto (Probe.second (fun t => Bare.field a β 1 m d e x (V t))) (𝓝[≠] 0)
      (𝓝 ((Bare.multiplier a β d * Clover.leading A x e:ℝ):ℂ)) := by
    apply z.congr'
    filter_upwards with t
    simp only [Probe.second,Bare.field,Q,zero_of_jet h,flat_Y,Function.comp_apply,
      Complex.ofReal_neg,div_eq_mul_inv,mul_pow,← inv_pow]
    ring
  exact ((Complex.continuous_ofReal.tendsto _).comp
    ((Complex.continuous_re.tendsto _).comp b)).congr
    (fun t => (symmetric_second _ t).symm)

#print axioms quadratic_clover
#print axioms clover_lead
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
