import TorusStressRegrid
import TorusStressMixed
/-! A point profile forces joint convergence at every moving positive multiplier. -/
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

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}

lemma PointData.cont (w : PointData k P) : ContinuousOn P sizes := by
  have a := continuous_returns (thermalNode (R:=1)) (fun q => (firstReal k q:ℂ)) sizes
    (fun L => (P L:ℂ)) (fun L e => ⟨thermal_samples one_pos L e,(w L e).ofReal⟩)
  simpa [Function.comp_def] using Complex.continuous_re.comp_continuousOn a

lemma PointData.ray_cont (w : PointData k P) (e : L ∈ sizes) (p : 0 < t) :
    ContinuousAt (ray P L) t := by
  have d : Tendsto (fun u => fun j => L j/u) (𝓝 t) (𝓝[sizes] fun j => L j/t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun j =>
      tendsto_const_nhds.div tendsto_id p.ne',?_⟩
    filter_upwards [lt_mem_nhds p] with u a j
    exact div_pos (e j) a
  exact (w.cont _ (show (fun j => L j/t) ∈ sizes from fun j => div_pos (e j) p)).tendsto.comp d

lemma PointData.curve_cont (w : PointData k P) (e : L ∈ sizes) (p : 0 < t) :
    ContinuousAt (pointRay P L) t :=
  ((w.ray_cont e p).sub (w.ray_cont (L:=fun _ => 1) (fun _ => one_pos) p)).div
    (continuousAt_id.pow 4) (pow_ne_zero _ p.ne')

theorem PointData.joint (w : PointData k P) (e : L ∈ sizes)
    (d : Tendsto Q l (approach thermalNode L)) (p : 0 < t) (b : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => mark (Q i) k (T i)) l (𝓝 (pointRay P L t)) := by
  obtain ⟨h,g⟩ := both_boxes d p b
  have m := (w _ (fun j => div_pos (e j) p)).comp h
  have n := (w _ (fun _ => div_pos one_pos p)).comp g
  refine ((m.sub n).div (b.pow 4) (pow_ne_zero _ p.ne')).congr' ?_
  filter_upwards [small_round d p b] with i y
  exact (mark_regrid _ k y.1 y.2).symm

end YMCS.Marked.Stress
end
