import ParityPhaseResidual
/-!
# First-scale decomposition of the interacting level-one response

The measured Wilson kernel and the remaining terms of grade six
are separated explicitly. Both retain the exponential separation
gain. The error beyond their sum has two extra powers of epsilon.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open PairStep.Inherited YMCS.Curvature YMCS.Curvature.Scales
variable (S : LadderScheme l τ 1)


variable {Z : Cluster.Sample} {s : PairStep 1} {x z : ℝ}
    (h : started S Z x s) (spacing : x = z * s.output)


open Bare

include h spacing in
lemma weight_six : s.weight * layerPrice s ≤ initialPrice S z x 1 := by
  obtain ⟨_,_,_,width,d,f,_⟩ := h
  rw [layerPrice,← mul_assoc]
  refine payment s.pos s.scale spacing S.setup.room.scale width.ge
    2 1 5 s.wp'.le ?_ d.ge
  rw [PairStep.weight,f 0,f 1]
  exact le_of_eq (by ring)

include h spacing in
theorem initial_wilson (v : FirstRows s) :
    ∃ T : CoreForm s.E s.p.t 0,
    |s.weight * phaseCumulant v T| ≤ initialPrice S z x 1 ∧
    |s.weight * quarticAndDrift v| ≤ initialPrice S z x 1 ∧
    |s.value.im - s.weight * (phaseCumulant v T + quarticAndDrift v)| ≤ initialPrice S z x 2 := by
  obtain ⟨T,_,_⟩ := v.pair.2 0 (by simpa using s.p.room.live.le)
  have b := h.2.1
  have re := h.2.2.2.2.2.2
  obtain ⟨u,t⟩ := two_prices v T b re
  refine ⟨T,?_,?_,?_⟩
  · rw [abs_mul,abs_of_pos s.wp']
    exact (mul_le_mul_of_nonneg_left u s.wp'.le).trans (weight_six S h spacing)
  · rw [← residual_formula v T b,abs_mul,abs_of_pos s.wp']
    exact (mul_le_mul_of_nonneg_left t s.wp'.le).trans (weight_six S h spacing)
  rw [← residual_formula v T b,← signed_six v T b re,v.phase_response re]
  exact (initial_phase S h spacing v).2

#print axioms initial_wilson
end YMCS.Torus.ParityClover.Grid
end
