import CloverShellLayoutReference
/-! The unscaled diagonal difference vanishes for all approaches to the reference cube, even off the exact cube sequence. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

theorem unit_discrepancy :
    Tendsto discrepancy (approach thermalNode (fun _ => 1)) (𝓝 0) := by
  let L : Period := fun _ => 1
  have z : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  have v (d : Axis) : Tendsto (fun q : Mesh 1 => |lengths q d-q.a*q.ref.val|)
      (approach thermalNode L) (𝓝 0) := by
    have a := ((tendsto_pi_nhds.mp z.snd_nhds d).sub (old_length (r:=id) (L:=L) tendsto_id)).abs
    simp only [L,sub_self,abs_zero] at a
    exact a
  have y := ((v 2).add (v 0)).add (v 1)
  rw [zero_add,zero_add] at y
  exact y

theorem unit_difference (k : ℤ) :
    Tendsto (fun q : Mesh 1 => q.a^3 * firstReal k q)
      (approach thermalNode (fun _ => 1)) (𝓝 0) := by
  obtain ⟨K,_,u⟩ := diagonal_change k (L:=fun _ => 1) (fun _ => zero_lt_one)
  have t := unit_discrepancy.const_mul K
  rw [mul_zero] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [u] with q a
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos q.pos _),mul_comm]
  exact a

end Unpaired

end YMCS.Marked.Shell
end
