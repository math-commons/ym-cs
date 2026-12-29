import CloverShellLayoutSweep
/-! Every injective assignment of the marks to complete cells is a valid three-axis transfer arrangement. -/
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

def distribute (r : ℕ) (v : Fin n → Index) (u : Fin n → Probe) :=
  march r 1 (fun j => v j 1) (march r 0 (fun j => v j 0) (march r 2 (fun j => v j 2) u))

lemma one_slice {v : Fin n → Index} (h : Function.Injective v) (w : S.Nonempty)
    (a : ∀ p ∈ S, v p 0 = b) (c : ∀ p ∈ S, v p 1 = j) (l : ∀ p ∈ S, v p 2 = m)
    (g : ∀ p, P (u p) 1 (z p)) : P (together S u) S.card (∑ p ∈ S, z p) := by
  obtain ⟨p,t⟩ := w
  have q : S = {p} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨t,fun y k => h ?_⟩
    funext d
    fin_cases d
    · exact (a y k).trans (a p t).symm
    · exact (c y k).trans (c p t).symm
    · exact (l y k).trans (l p t).symm
  rw [q,together_one,card_singleton,sum_singleton]
  exact g p

theorem grid_placement (N : Shape) {v : Fin n → Index} (h : Function.Injective v)
    (w : 0 < n) (l : ∀ j d, (r+1)*(v j d+1)+2*i < (N d).val)
    (b : ∀ j d, block r d (u j)) (g : ∀ j, P (u j) 1 (z j)) :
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
  exact one_slice h v₂ (b:=d) (j:=j) (fun p z => u₀ p (e z))
    (fun p z => c p (t (e z))) q g

end Unpaired

end YMCS.Marked.Shell
end
