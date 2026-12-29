import TorusStressBridge
/-! Chain rule for one changing side with moving transverse periods. -/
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


variable {T X Y : ℝ → ℝ}

lemma Regular.along (h : Regular P) (p : 0 < T t) (r : 0 < X t) (s : 0 < Y t)
    (d : HasDerivAt T a t) (b : ContinuousAt X t) (c : ContinuousAt Y t) :
    HasDerivAt (fun u => rect P (T u) (X u) (Y u) - rect P (T t) (X u) (Y u))
      (a * force (rect P) (T t) (X t) (Y t)) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have g := bridge_limit h.trace (tendsto_const_nhds (x:=T t)) d.continuousAt.tendsto X Y
  have m := (h.forces p r s g b.tendsto c.tendsto).mono_left (nhdsWithin_le_nhds
    (s:={t}ᶜ))
  refine ((hasDerivAt_iff_tendsto_slope.mp d).mul m).congr' ?_
  have e := (d.continuousAt.eventually (lt_mem_nhds p)).and
    ((b.eventually (lt_mem_nhds r)).and (c.eventually (lt_mem_nhds s)))
  filter_upwards [e.filter_mono nhdsWithin_le_nhds] with u l
  rw [slope_def_field,slope_def_field,sub_self,sub_zero,
    (bridge_exists h.trace (T t) (T u) (X u) (Y u)).choose_spec.2 p l.1 l.2.1 l.2.2]
  unfold bridge
  ring

end YMCS.Marked.Stress
end
