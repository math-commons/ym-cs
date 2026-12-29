import CloverShellLayoutUnit
/-! Several labels may occupy a leaf. Cardinalities and additive heights still count all insertions. -/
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
theorem grid_group (N : Shape) {v : Fin n → Index} 
    (w : 0 < n) (l : ∀ j d, (r+1)*(v j d+1)+2*i < (N d).val)
    (b : ∀ j d, block r d (u j)) (g : ∀ A : Finset (Fin n), A.Nonempty → P (together A u) A.card (∑ p ∈ A, z p)) :
    laid r i N P (together univ (distribute r v u)) n (∑ j, z j) := by
  have a : (univ : Finset (Fin n)).card = n := by simp
  have y : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,w⟩,mem_univ _⟩
  unfold laid Grid distribute
  conv => arg 7; rw [← a]
  refine march_across (by decide : second 1 = 2) y (fun j _ => l j 1)
    (fun j _ => side (by decide : (1:Axis) ≠ 0) _ (side (by decide : (1:Axis) ≠ 2) _ (b j 1))) ?_
  intro A _ j c v₁
  refine march_across (by decide : first 0 = 2) v₁ (fun j _ => l j 0)
    (fun j _ => side (by decide : (0:Axis) ≠ 2) _ (b j 0)) ?_
  intro B t d u₀ v₀
  refine march_across (by decide : (Equiv.refl Axis) 2 = 2) v₀ (fun j _ => l j 2)
    (fun j _ => b j 2) ?_
  intro C e m q v₂
  exact g C v₂
end Unpaired

end YMCS.Marked.Shell
end
