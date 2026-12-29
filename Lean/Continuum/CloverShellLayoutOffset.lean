import CloverShellOpColumnTail
/-! An offset avoiding the last unit of every occupied interval, uniform for any finite family. -/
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

lemma free_index (x : Fin n → ℕ) : ∃ j ≤ n, ∀ d, x d % (n+1) ≠ j := by
  by_contra! e
  have v : range (n+1) ⊆ univ.image (fun d => x d % (n+1)) := by
    intro j a
    obtain ⟨d,p⟩ := e j (Nat.le_of_lt_succ (mem_range.mp a))
    exact mem_image.mpr ⟨d,mem_univ _,p⟩
  have b := (card_le_card v).trans card_image_le
  simp at b

lemma offset_index (x : Fin n → ℕ) : ∃ j ≤ n, ∀ d, (x d+j) % (n+1) < n := by
  obtain ⟨k,h,b⟩ := free_index x
  refine ⟨n-k,by omega,fun d => ?_⟩
  have v := b d
  have z := Nat.mod_lt (x d) (show 0 < n+1 by omega)
  rw [← Nat.mod_add_mod]
  by_cases w : x d % (n+1) + (n-k) < n+1
  · rw [Nat.mod_eq_of_lt w]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

end Unpaired

end YMCS.Marked.Shell
end
