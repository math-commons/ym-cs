import TorusStressCancel
/-! An explicit sequence of signed partition measurements converges to the physical dilation derivative. No absolute phase replacement. -/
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

open Torus.Bridge.Chart
open Torus.Vacuum.Forest (count)
variable {q : Mesh 1} {S : Shape}

open Shell

def sheetRead (k : ℤ) (q : Mesh 1) :=
  dilation (beta 1 q.a) k q.sides - volumeRatio q * dilation (beta 1 q.a) k (cube q.ref)

lemma sheet_eq (k : ℤ) (q : Mesh 1) :
    sheetRead k q = ticks3 q k q.sides - volumeRatio q * ticks3 q k (cube q.ref) := by
  have w : count q.sides = volumeRatio q * count (cube q.ref) := (cube_vol q).symm
  rw [sheetRead,ticks3_cancel,ticks3_cancel,w]
  ring

lemma mesh_axes (L : Period) :
    Tendsto (fun q : Mesh 1 => q.a) (approach thermalNode L) (𝓝 0) ∧
    Tendsto (lengths (R:=1)) (approach thermalNode L) (𝓝 L) := by
  have v : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  exact ⟨v.fst_nhds,v.snd_nhds⟩

theorem sheet_limit (f : Replicas.Profile k P) (w : Regular P) (e : L ∈ sizes) :
    Tendsto (sheetRead k) (approach thermalNode L) (𝓝 (stress P L 1)) := by
  obtain ⟨d,b⟩ := mesh_axes L
  have r := (mesh_axes (fun _ => 1)).2.comp (ref_grid_limit L)
  have a := ticks3_limit (Q:=id) (S:=Mesh.sides) f w d e b
  have c := ticks3_limit (Q:=id) (S:=fun q => cube q.ref) f w d (L:=fun _ => 1)
    (fun _ => one_pos) r
  have j := relative_volume (show (0:ℝ)<1 from one_pos) L
  rw [one_pow,div_one] at j
  exact (a.sub (j.mul c)).congr fun q => (sheet_eq k q).symm

end YMCS.Marked.Stress
end
