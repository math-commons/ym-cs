import TorusStressAxis
/-! A three-coordinate chain rule obtained without differentiating the heat-list labels. -/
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

lemma cycle_two (w : Five.Trace D) (p : 0 < t) (r : 0 < x) (s : 0 < y) :
    D t x y = D x y t := (w.turn r s p).symm

theorem Regular.curve (h : Regular P) (p : 0 < T t) (r : 0 < X t) (s : 0 < Y t)
    (d : HasDerivAt T a t) (e : HasDerivAt X b t) (f : HasDerivAt Y z t) :
    HasDerivAt (fun u => rect P (T u) (X u) (Y u))
      (a * force (rect P) (T t) (X t) (Y t) +
       b * force (rect P) (X t) (Y t) (T t) +
       z * force (rect P) (Y t) (T t) (X t)) t := by
  have i := h.along p r s d e.continuousAt f.continuousAt
  have j := h.along r s (T:=X) (X:=Y) (Y:=fun _ => T t) p e f.continuousAt continuousAt_const
  have v := (force_at h.trace s p r).comp t f
  rw [mul_comm] at v
  apply ((i.add j).add v).congr_of_eventuallyEq
  filter_upwards [e.continuousAt.eventually (lt_mem_nhds r),
    f.continuousAt.eventually (lt_mem_nhds s)] with u g q
  change rect P (T u) (X u) (Y u) = rect P (T u) (X u) (Y u) - rect P (T t) (X u) (Y u) +
    (rect P (X u) (Y u) (T t) - rect P (X t) (Y u) (T t)) + rect P (Y u) (T t) (X t)
  rw [cycle_two h.trace p g q,cycle_two h.trace r q p]
  ring

end YMCS.Marked.Stress
end
