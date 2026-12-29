import TorusStressMovingMark
import TorusStressIntegral
/-! Compact multiplier intervals give uniform convergence and convergence of integrated insertions. -/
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

theorem PointData.locally (w : PointData k P) (e : L ∈ sizes) :
    TendstoLocallyUniformlyOn (fun q => mark q k) (pointRay P L)
      (approach thermalNode L) (Set.Ioi 0) := by
  refine isOpen_Ioi.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_
  intro t p
  let l := (approach (thermalNode (R:=1)) L) ×ˢ 𝓝 t
  have y : Tendsto (@Prod.snd (Mesh 1) ℝ) l (𝓝 t) := tendsto_snd
  have m := w.joint e (Q:=Prod.fst) tendsto_fst p y
  exact (((w.curve_cont e p).tendsto.comp y).prodMk_nhds m).mono_right (nhds_le_uniformity _)

theorem PointData.thru (w : PointData k P) (e : L ∈ sizes) (p : 0 < t) :
    Tendsto (fun q => Stress.thru (mark q k) t) (approach thermalNode L)
      (𝓝 (Stress.thru (pointRay P L) t)) := by
  letI : (approach (thermalNode (R:=1)) L).IsCountablyGenerated := by
    unfold approach
    infer_instance
  have d : TendstoUniformlyOn (fun q => mark q k) (pointRay P L)
      (approach thermalNode L) (Set.uIcc 1 t) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_uIcc).mp
      ((w.locally e).mono fun _ j => pos_span p j)
  exact d.tendsto_intervalIntegral_of_continuousOn
    (.of_forall fun q => (mark_cont q k).on_span p)

end YMCS.Marked.Stress
end
