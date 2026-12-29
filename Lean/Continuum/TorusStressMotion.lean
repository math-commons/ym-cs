import TorusStressRay
/-! Continuity of the predicted response as the rectangle and relative coupling vary. -/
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

variable {A : ι → Period} {T : ι → ℝ}

lemma Regular.radial_limit (h : Regular P) (e : L ∈ sizes) (p : 0 < t)
    (b : Tendsto A l (𝓝 L)) (d : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => radial P (A i) (T i)) l (𝓝 (radial P L t)) := by
  have s (j : Axis) := (tendsto_pi_nhds.mp b j).div d p.ne'
  have v (j : Axis) := (tendsto_pi_nhds.mp b j).neg.div (d.pow 2) (pow_ne_zero 2 p.ne')
  have a (j : Axis) := div_pos (e j) p
  exact (((v 2).mul (h.forces (a 2) (a 0) (a 1) (s 2) (s 0) (s 1))).add
    ((v 0).mul (h.forces (a 0) (a 1) (a 2) (s 0) (s 1) (s 2)))).add
      ((v 1).mul (h.forces (a 1) (a 2) (a 0) (s 1) (s 2) (s 0)))

theorem Regular.stress_limit (h : Regular P) (e : L ∈ sizes) (p : 0 < t)
    (b : Tendsto A l (𝓝 L)) (d : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => stress P (A i) (T i)) l (𝓝 (stress P L t)) := by
  have u := h.radial_limit (L:=fun _ => 1) (fun _ => one_pos) p tendsto_const_nhds d
  exact (h.radial_limit e p b d).sub
    ((tendsto_finsetProd _ (fun j _ => tendsto_pi_nhds.mp b j)).mul u)

end YMCS.Marked.Stress
end
