import ParityMeanReality
/-!
# Reality of the third high derivative at a moving center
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
namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet YMCS.Curvature.Scales
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)

open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
variable (r : ∀ i U V, (s.φ i U).im = (s.φ i V).im)
    {u : AngleSlot s.M → ℝ} (b : ‖u‖ ≤ s.p.c)
include r b

theorem background_cubic (i : Fin 2) (X : Modes s.l s.M)
    (hx : X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε)) :
    (Torus.WilsonLoop.Marked.piece s.p.s₂ s.ε (fun j => (u j:ℂ)) (v.D i) 3 X).im = 0 := by
  obtain ⟨T,c,field⟩ := v.pair.2 u b
  have disk := unit_box (b.trans (chart_small s.p).le)
  have d : ∀ j, ‖(u j:ℂ)‖ ≤ 1 := by intro j; simpa using disk j
  have z := Ray.limit s.p.s₂ s.ε (fun j => (u j:ℂ)) (v.D i) X d (high_unit s.src X hx) 3
  have y := (Complex.continuous_im.tendsto _).comp
    (z.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  refine tendsto_nhds_unique y (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with t ht e
  have l : |t| ≤ 1 := by simpa using e
  have f := r i (Comparison.displaced T s.ε (t • X))
    (Comparison.displaced T s.ε ((0:ℝ) • X))
  rw [field i _ (Ray.ball_scale X hx l),
    field i _ (Ray.ball_scale X hx (by simp : |(0:ℝ)| ≤ 1))] at f
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.add_im] at f
  have h := add_right_cancel (mul_left_cancel₀ (s.wp i).ne' f)
  rw [Ray.eval,Ray.eval,Complex.ofReal_zero,zero_mul,Complex.zero_im,
    Ray.split _ _ _ _ _ d (high_unit s.src X hx) 1 l,
    Ray.split _ _ _ _ _ d (high_unit s.src X hx) 2 l] at h
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.add_im,v.background_tangent r b i X hx,v.background_quadratic r b i X hx,
    zero_add] at h
  have e₀ := (mul_eq_zero.mp h).resolve_left ht
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp e₀).resolve_left ht)).resolve_left ht).symm

theorem background_third_real (i : Fin 2) (X : Free s.l s.M ⊕ Fin 2 → Colour.Triple) :
    (Response.Y v.probes v.P BoundMarks.tag (hereFactors s u) v.spare i 3 X).im = 0 := by
  unfold probes hereFactors
  rw [BoundMarks.background_mark,v.temp]
  exact v.background_cubic r b i _
    (by simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P X)

#print axioms background_third_real
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
