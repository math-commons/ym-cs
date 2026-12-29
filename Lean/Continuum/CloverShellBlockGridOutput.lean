import CloverShellBlockGridDepth
/-! At mesoscopic depth the stopping coupling and the remaining counts diverge. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

variable {θ : ℝ}

theorem output_grows (u : 1 < b) (a : 0 ≤ θ) (c : θ < 1) :
    Tendsto (fun q => S.len q / radixStep b θ q) (approach thermalNode L) atTop := by
  refine tendsto_atTop.2 fun j => ?_
  have v := (radix_small u a c L).2.const_mul (j:ℝ)
  rw [mul_zero] at v
  obtain ⟨t,h₁,h₂⟩ := exists_between S.pos
  filter_upwards [v.eventually (gt_mem_nhds h₁), S.reaches.eventually (lt_mem_nhds h₂)] with q m w
  have h := lt_trans m w
  rw [Nat.le_div_iff_mul_le (radix_pos u _ q)]
  simp only [id_eq] at h
  rw [mul_left_comm] at h
  have k := le_of_mul_le_mul_left h.le q.pos
  exact_mod_cast k

theorem stop_grows (u : 1 < b) (a : 0 ≤ θ) (c : θ < 1) (L : Period) :
    Tendsto (fun q => (4/q.a) / (radixStep b θ q:ℝ)) (approach thermalNode L) atTop := by
  refine tendsto_atTop.2 fun j => ?_
  have v := (radix_small u a c L).2.const_mul j
  rw [mul_zero] at v
  filter_upwards [v.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 4))] with q h
  rw [le_div_iff₀ (by exact_mod_cast radix_pos u θ q : 0 < (radixStep b θ q:ℝ)),
    le_div_iff₀ q.pos,mul_right_comm,mul_assoc]
  exact h.le
end Unpaired

end YMCS.Marked.Shell
end
