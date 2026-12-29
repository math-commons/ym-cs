import TorusStressAxes
/-! A completely accepted-law dilation response with independent widths and histories on the two rectangles. -/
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
variable {W : ι → ℕ} {w : ℕ}

open Torus.Vacuum.Forest (count)
variable {R₀ : Selection}

def score (k : ℤ) (R R₀ : Selection) (W H : Mesh 1 → ℕ) (q : Mesh 1) :=
  sumRead q k R (W q) q.sides - volumeRatio q * sumRead q k R₀ (H q) (cube q.ref)

def thin (W : Mesh 1 → ℕ) (L : Period) :=
  tracks Mesh.a (approach thermalNode L) W 0 ∧ ∀ᶠ q in approach thermalNode L, 0 < W q

theorem score_limit (f : Replicas.Profile k P) (w : Regular P)
    (g : Reliable k R) (j : Reliable k R₀) (e : L ∈ sizes)
    {W H : Mesh 1 → ℕ} (b : thin W L) (c : thin H L) :
    Tendsto (score k R R₀ W H) (approach thermalNode L) (𝓝 (stress P L 1)) := by
  obtain ⟨d,t⟩ := mesh_axes L
  have r := (mesh_axes (fun _ => 1)).2.comp (ref_grid_limit L)
  have a := sum_limit (Q:=id) (S:=Mesh.sides) f w g d e t b.1 b.2
  have y₀ := sum_limit (Q:=id) (S:=fun q => cube q.ref) f w j d (L:=fun _ => 1)
    (fun _ => one_pos) r c.1 c.2
  have m := relative_volume (show (0:ℝ)<1 from one_pos) L
  rw [one_pow,div_one] at m
  refine (a.sub (m.mul y₀)).congr fun q => ?_
  have z : count q.sides = volumeRatio q * count (cube q.ref) := (cube_vol q).symm
  simp only [id_eq,score,z]
  ring

end YMCS.Marked.Stress
end
