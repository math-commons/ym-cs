import ParityDualPair
/-!
# Reading the exact second-order coefficient of a charged tail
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

open YMCS.Degrees YMCS.MeanSeries
namespace Probe
variable {J : Type} (F : Series J) (u : J → ℝ) (h : ∀ i, |u i| ≤ 1)
include h

theorem series_second :
    Tendsto (second (Degrees.ray u F)) (𝓝[≠] 0)
      (𝓝 (Degrees.ray u (degreePart 2 F) 1)) := by
  let q := Degrees.ray u (degreePart 2 F) 1
  have n : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left
        (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht using neg_ne_zero.mpr ht
  have a := vanish u h F
  have b := (((a.add (a.comp n)).div_const 2).const_add q)
  rw [add_zero,zero_div,add_zero] at b
  refine b.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with t ht e
  have d : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have k : |t| ≤ 1 := by simpa using e
  simp only [Function.comp_apply,second,Degrees.polynomial u h F k,
    Degrees.polynomial u h F (show |-t| ≤ 1 by rwa [abs_neg]),q,Complex.ofReal_neg]
  field_simp
  ring

#print axioms series_second
end Probe
end YMCS.Marked.XJ.Match.Compatible
end
