import TorusStressCompact
import TorusStressNoJump
/-! A limiting first reading vanishes at the reference cube and identifies the averaged mark. -/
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

theorem PointData.unit (w : PointData k P) (e : L ∈ sizes) :
    pointRay P L 1 = P L := by
  letI := thermal_samples one_pos L e
  have d := w.joint e (Q:=id) tendsto_id one_pos (T:=fun _ => 1) tendsto_const_nhds
  exact tendsto_nhds_unique d ((w L e).congr fun q => (mark_unit q k).symm)

theorem PointData.anchor (w : PointData k P) : P (fun _ => 1) = 0 := by
  rw [← w.unit (L:=fun _ => 1) (fun _ => one_pos)]
  simp [pointRay]

theorem PointData.mean (w : PointData k P) (e : L ∈ sizes) :
    MeanLimit (approach thermalNode L) (fun q => Stress.thru (mark q k)) (P L) := by
  have c : OnPos (pointRay P L) := fun _ => w.curve_cont e
  have d := c.primitive one_pos
  rw [w.unit e] at d
  exact ⟨_,d,(lt_mem_nhds (show (0:ℝ)<1 from one_pos)).mono fun _ p => w.thru e p⟩

end YMCS.Marked.Stress
end
