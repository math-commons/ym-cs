import CloverShellBlockGridRadix
/-! The high difference estimates require only an upper bound on the block length. -/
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

theorem SparseScale.lower {M U : Mesh 1 → ℕ} {h : ℕ}
    (v : SparseScale L M n h) (p : ∀ q, 0 < U q) (e : ∀ q, U q ≤ M q) : SparseScale L U n h := by
  refine ⟨p,v.near ⟨1,fun q => by rw [one_mul]; exact e q⟩,?_⟩
  refine squeeze_zero (fun q => by have := q.pos; positivity) (fun q => ?_) v.rate
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg q.pos.le (by positivity))
    (mul_le_mul_of_nonneg_left ?_ q.pos.le) _) (pow_nonneg q.pos.le _)
  exact_mod_cast e q

theorem radix_scale {θ : ℝ} (g : 1 < b) (a : 0 ≤ θ) (u : θ < 1) (n : ℕ) :
    ∃ h, ∀ L, SparseScale L (radixStep b θ) n (h+1) := by
  obtain ⟨h,v⟩ := any_power a u n
  exact ⟨h,fun L => (v L).lower (radix_pos g θ) (radix_le b θ)⟩
end Unpaired

end YMCS.Marked.Shell
end
