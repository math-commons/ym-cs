import ParityDualSplit
import ParityReferenceLead
/-!
# Reading a simultaneous second-order limit in the symmetric probe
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
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray

theorem second_factor {a b F : ℝ → ℂ} {c w : ℂ} (k : Tendsto F (𝓝 0) (𝓝 c))
    (e : ∀ᶠ t : ℝ in 𝓝 0, a t - b t = w * ((t:ℂ)^2 * F t)) :
    Tendsto (fun t => Probe.second a t - Probe.second b t) (𝓝[≠] 0) (𝓝 (w*c)) := by
  have n : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg : Continuous (fun t : ℝ => -t)).tendsto 0
  have y := (((k.add (k.comp n)).const_mul w).div_const 2).mono_left
    (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  rw [show w*(c+c)/2 = w*c by ring] at y
  refine y.congr' ?_
  filter_upwards [self_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds,
    (n.eventually e).filter_mono nhdsWithin_le_nhds] with t ht q r
  change a (-t) - b (-t) = _ at r
  have j : a 0 - b 0 = 0 := by simpa using e.self_of_nhds
  have d : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [Probe.second_sub,Probe.second,q,r,j]
  simp only [Function.comp_apply,Complex.ofReal_neg]
  field_simp
  ring

theorem vel_sum (x y : Fields N) :
    vel (asSpace (x+y)) = vel (asSpace x) + vel (asSpace y) := by
  funext e i j
  fin_cases i <;> fin_cases j <;> simp [vel,asSpace,Vacuum.algebra] <;> ring

#print axioms second_factor
#print axioms vel_sum
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
