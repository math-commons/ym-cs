import CloverShellSmoothGrowth
/-! Order 3n+1 differences vanish at the full physical normalization for any bounded number of lattice intervals. -/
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
variable {x : Mesh 1 → Fin n → ℕ} {y : Mesh 1 → Fin n → Index}

theorem products_limit (l : ℕ) (p : Fin n → Label) (c : ∀ q, jump q ≤ m)
    (e : ∀ᶠ q in approach thermalNode L, Margin S T q (x q) (y q)) :
    Tendsto (fun q => variation (jump q) (productsAt l q (A.len q) (E.len q) (x q) (y q) p)
      (3*n+1) (S.len q)) (approach thermalNode L) (𝓝 0) := by
  have z (h : ℕ) : Tendsto (fun q : Mesh 1 => q.a*(jump q:ℝ)^h)
      (approach thermalNode L) (𝓝 0) := by
    have b := (spacing L).mul_const ((m:ℝ)^h)
    rw [zero_mul] at b
    refine squeeze_zero (fun q => mul_nonneg q.pos.le (by positivity)) (fun q => ?_) b
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast c q) h) q.pos.le
  have g : Reaches L jump 0 := ⟨le_rfl,by simpa only [pow_one] using z 1⟩
  obtain ⟨C,_,v⟩ := products_high S T A E l (3*n+1) n g
  have a := (z (3*n+1)).const_mul C
  rw [mul_zero] at a
  refine squeeze_zero_norm' ?_ a
  filter_upwards [v,e] with q w u
  refine (w _ _ u p).trans_eq ?_
  rw [mul_pow,pow_succ q.a]
  have := q.pos
  field_simp
end Unpaired

end YMCS.Marked.Shell
end
