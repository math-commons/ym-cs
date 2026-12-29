import TorusStressProfile
/-! The time derivative varies continuously even when both transverse periods and the time move. -/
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

variable {T X Y U : ι → ℝ}
variable {β : ℝ} {q : Mesh 1}

lemma Regular.forces (h : Regular P) (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (d : Tendsto T l (𝓝 t)) (b : Tendsto X l (𝓝 x)) (c : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => force (rect P) (T i) (X i) (Y i)) l (𝓝 (force (rect P) t x y)) := by
  have m := h.values p r s d b c
  have a := (b.eventually (lt_mem_nhds r)).and (c.eventually (lt_mem_nhds s))
  apply from_secants p (force_at h.trace p r s)
  · intro u v j
    refine ⟨_,(m.sub (h.values v r s tendsto_const_nhds b c)).div
      (d.sub_const u) (sub_ne_zero.mpr j.ne'),?_⟩
    filter_upwards [a,d.eventually (lt_mem_nhds j)] with i e w
    have g := lt_trans v w
    have q := (h.trace.convex e.1 e.2).slope_le_of_hasDerivAt (Set.mem_Ioi.mpr v)
      (Set.mem_Ioi.mpr g) w (force_at h.trace g e.1 e.2)
    rwa [slope_def_field] at q
  intro u j
  have v := p.trans j
  refine ⟨_,((h.values v r s tendsto_const_nhds b c).sub m).div
    (d.const_sub u) (sub_ne_zero.mpr j.ne'),?_⟩
  filter_upwards [a,d.eventually (lt_mem_nhds p),d.eventually (gt_mem_nhds j)] with i e g w
  have q := (h.trace.convex e.1 e.2).le_slope_of_hasDerivAt (Set.mem_Ioi.mpr g)
    (Set.mem_Ioi.mpr v) w (force_at h.trace g e.1 e.2)
  rwa [slope_def_field] at q

end YMCS.Marked.Stress
end
