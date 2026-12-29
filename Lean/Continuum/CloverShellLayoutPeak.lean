import CloverShellLayoutGroup
/-! At each nonempty leaf use a mark of maximal height. This costs only a factor of the total order in the exponent. -/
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
variable {S A : Finset (Fin n)} {u : Fin n → Probe} {z : Fin n → ℝ} {x : Fin n → ℕ}
variable {e : Axis} {π : Perm}

def manyLit (β : ℝ) (n i : ℕ) (f : Probe) (_ : ℕ) (t : ℝ) := lit β n i f 1 t

lemma hit_peak (g : 0 < β) (h : 0 < n) (a : S.Nonempty) (l : ∀ j, 0 ≤ z j)
    (b : ∀ j, lit β n i (u j) 1 (z j)) :
    manyLit β n i (together S u) S.card (∑ j ∈ S, z j/n) := by
  obtain ⟨j,v,t⟩ := exists_max_image S z a
  obtain ⟨x,d⟩ := (b j).2
  refine ⟨rfl,x,fun U y => ?_⟩
  have e : (u j).f (input U) ≠ 0 := fun p => y (prod_eq_zero v p)
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (d U e)
  rw [← sum_div,div_le_iff₀ (by positivity),mul_comm]
  refine (sum_le_sum t).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ n by
    simpa using card_le_univ S)) (l _)

lemma nonnegative_height (a : Choices β) : 0 ≤ heightAt a := by
  rcases a with (d|d)|d <;> simp [heightAt]

end Unpaired

end YMCS.Marked.Shell
end
