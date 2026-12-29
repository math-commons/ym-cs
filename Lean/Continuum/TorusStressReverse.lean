import TorusStressPinch
/-! The signed, iterated secant tests are also necessary. No uniformity in the window size is assumed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}

theorem MeanLimit.iff_pinch (w : MeanLimit l B z) :
    Tendsto M l (𝓝 z) ↔ Pinch l B M := by
  refine ⟨fun m ε e => ?_,w.read⟩
  obtain ⟨f,a,b⟩ := w.chords
  constructor
  · filter_upwards [b.filter_mono nhdsWithin_le_nhds,
      (a.mono_left (nhdsLT_le_nhdsNE 1)).eventually (gt_mem_nhds (lt_add_of_pos_right z e))]
      with u q r
    exact (q.eventually_lt (m.add_const ε) r).mono fun _ v => v.le
  filter_upwards [b.filter_mono nhdsWithin_le_nhds,
    (a.mono_left (nhdsGT_le_nhdsNE 1)).eventually
      (lt_mem_nhds (show z-ε < z by linarith))] with u q r
  exact (m.eventually_lt (q.add_const ε) (sub_lt_iff_lt_add.mp r)).mono fun _ v => v.le

end YMCS.Marked.Stress
end
