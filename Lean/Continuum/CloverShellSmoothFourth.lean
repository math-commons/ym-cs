import CloverShellSmoothDelta
/-! Fourth finite differences of the physically scaled diagonal tend to zero, even with a nonconstant step. -/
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
variable {D₀ : ℝ} {jump : Mesh 1 → ℕ}

def smallStep (L : Period) (jump : Mesh 1 → ℕ) :=
  Reaches L jump 0 ∧ Tendsto (fun q : Mesh 1 => q.a*(jump q:ℝ)^4)
    (approach thermalNode L) (𝓝 0)

theorem fourth_limit (l : ℕ) (p : Label) (c : smallStep L jump) :
    Tendsto (fun q => variation (jump q) (responseAt l q (A.len q) (E.len q) p)
      4 (S.len q)) (approach thermalNode L) (𝓝 0) := by
  obtain ⟨C,_,v⟩ := physical_change S A E l 3 c.1
  have y := c.2.const_mul C
  rw [mul_zero] at y
  refine squeeze_zero_norm' ?_ y
  filter_upwards [v] with q t
  refine (t p).trans_eq ?_
  have := q.pos
  field_simp
  ring

lemma tiny_step (L : Period) (q : ∀ r, jump r ≤ 1) : smallStep L jump := by
  have a (n : ℕ) : Tendsto (fun r : Mesh 1 => r.a*(jump r:ℝ)^n) (approach thermalNode L) (𝓝 0) := by
    refine squeeze_zero (fun r => mul_nonneg r.pos.le (by positivity)) (fun r => ?_) (spacing L)
    exact mul_le_of_le_one_right r.pos.le (pow_le_one₀ (by positivity) (by exact_mod_cast q r))
  exact ⟨⟨le_rfl,by simpa only [pow_one] using a 1⟩,a 4⟩

end Unpaired

end YMCS.Marked.Shell
end
