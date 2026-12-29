import TorusStressDivisible
/-! The common theorem covers all three permutations and both ends of the layer. -/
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
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
open Shell.Unpaired Shell.MarkFlow

theorem deep_physical (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (e : L ∈ sizes) (i j m : Axis) (n : ℕ) :
    Tendsto (fun q => countDepth o τ o.val θ (patch q
      ((q.sides i).val + n*radixStep o.val θ q) (q.sides j).val (q.sides m).val))
      (aligned o θ L) atTop := by
  have v : aligned o θ L ≤ approach (thermalNode (R:=1)) L := inf_le_left
  have z : ∀ᶠ q in aligned o θ L, Divisible o θ q :=
    tendsto_principal.mp (tendsto_id.mono_left (show aligned o θ L ≤
      Filter.principal {q | Divisible o θ q} from inf_le_right))
  obtain ⟨d,h⟩ := mesh_axes L
  have g (c : Axis) := (tendsto_pi_nhds.mp h c).mono_left v
  have t := ((radix_small u a.le b L).2.const_mul (n:ℝ)).mono_left v
  have y := (g i).add t
  rw [mul_zero,add_zero] at y
  refine deep_patch (Q:=id) p u a b (d.mono_left v) (e i) (e j) (e m) ?_ (g j) (g m) ?_
  · apply y.congr
    intro q
    simp only [lengths,id_eq,Nat.cast_add,Nat.cast_mul]
    ring
  exact z.mono fun _ f => ⟨dvd_add (f i) (dvd_mul_left _ _),f j,f m⟩

theorem deep_cube (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (L : Period) (n : ℕ) :
    Tendsto (fun q => countDepth 1 τ o.val θ
      (patch q (q.ref.val+n) q.ref.val q.ref.val)) (approach thermalNode L) atTop := by
  have r := (mesh_axes (fun _ => 1)).2.comp (ref_grid_limit L)
  have s : Tendsto (fun q : Mesh 1 => q.a*q.ref.val) (approach thermalNode L) (𝓝 1) :=
    tendsto_pi_nhds.mp r 0
  have h := s.add ((mesh_axes L).1.mul_const (n:ℝ))
  rw [zero_mul,add_zero] at h
  have d : tracks (fun q : Mesh 1 => q.a) (approach thermalNode L) (fun q => q.ref.val+n) 1 :=
    h.congr fun q => by rw [Nat.cast_add,mul_add]
  have e := (patch_data (Q:=id) (N:=fun q => q.ref.val+n)
    (M:=fun q => q.ref.val) (J:=fun q => q.ref.val) (mesh_axes L).1
    one_pos one_pos one_pos d s s 0).1
  have c := measured_grows 1 p (grid_unlimited u a)
  apply ((pace_grows 1 p (cell_live one_pos one_pos one_pos) (c _ (cell_live one_pos one_pos one_pos))).comp e).congr
  intro q
  exact (actual_eq τ (o:=1) (q:=patch q (q.ref.val+n) q.ref.val q.ref.val)
    (cap:=measuredCap 1 τ (gridDepth o.val θ)) (fun _ => by simp)).symm

end YMCS.Marked.Stress
end
