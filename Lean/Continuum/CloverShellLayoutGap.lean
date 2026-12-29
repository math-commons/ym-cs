import CloverShellLayoutCell
/-! A common cut leaves an empty reserve in an arbitrary coordinate, including a cut through the old seam. -/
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

theorem gap {H : ℕ} (h : 0 < H) (w : (n+1)*H ≤ s)
    (x : Fin n → ℕ) :
    ∃ k ≤ s, H ≤ k ∧ ∀ d, x d + H ≤ k ∨ k ≤ x d := by
  obtain ⟨j,p,q⟩ := free_index (fun d => x d / H)
  refine ⟨(j+1)*H,(Nat.mul_le_mul_right H (by omega : j+1 ≤ n+1)).trans w,by rw [Nat.add_mul,one_mul]; omega,fun d => ?_⟩
  by_cases a : x d / H < j
  · have l := (Nat.div_lt_iff_lt_mul h).mp a
    rw [Nat.add_mul,one_mul]
    omega
  apply Or.inr
  apply (Nat.le_div_iff_mul_le h).mp
  have z : x d / H ≠ j := by
    intro e
    apply q d
    exact (congrArg (fun b => b%(n+1)) e).trans (Nat.mod_eq_of_lt (by omega))
  omega

lemma cut_gap {H : ℕ} (x k : ℕ) (p : k ≤ s) (a : x < s)
    (u : x+H ≤ k ∨ k ≤ x) (b : H ≤ k) :
    ∃ y : ℕ, y+H ≤ s ∧ (y:ZMod s) = (x:ZMod s)-k := by
  rcases u with q|q
  · refine ⟨x+s-k,by omega,?_⟩
    rw [Nat.cast_sub (by omega : k ≤ x+s),Nat.cast_add,ZMod.natCast_self,add_zero]
  refine ⟨x-k,by omega,?_⟩
  rw [Nat.cast_sub q]

end Unpaired

end YMCS.Marked.Shell
end
