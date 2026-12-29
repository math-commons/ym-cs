import CloverShellBoxList
/-! Uniform cubic overlap bound, with no volume or separation assumption. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}
variable {c : Fin n → Site N} {r s : ℕ} {y : Site N} {b e : Axis → ℤ}

def pairCover (r : ℕ) (c : Fin n → Site N) :=
  (univ : Finset (Fin n × Fin n)).biUnion fun i => patchBox r (c i.1 - c i.2)

lemma pairs_size (r : ℕ) (c : Fin n → Site N) :
    (pairCover r c).card ≤ n^2 * (2*r+1)^3 := by
  refine card_biUnion_le.trans ((sum_le_sum fun j _ => patch_size r (c j.1 - c j.2)).trans ?_)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,sq]

theorem collisions_size (a : W ⊆ patchList r c) (b : Q ⊆ patchList s c) :
    (collisions W Q).card ≤ n^2 * (2*(r+s)+1)^3 := by
  refine le_trans (card_le_card ?_) (pairs_size (r+s) c)
  intro v h
  obtain ⟨⟨x,y⟩,t,rfl⟩ := mem_image.mp h
  obtain ⟨u,w⟩ := mem_product.mp t
  obtain ⟨i,d⟩ := list_mem.mp (a u)
  obtain ⟨j,e⟩ := list_mem.mp (b w)
  exact mem_biUnion.mpr ⟨(i,j),mem_univ _,box_sub d e⟩

theorem collision_cubic (c : Fin n → Site N) (r : ℕ) :
    (collisions (patchList r c) (printSet c ∪ wings (patchList r c))).card ≤
      n^2 * (4*r+7)^3 := by
  rw [show 4*r+7 = 2*(r+(r+3))+1 by omega]
  exact collisions_size (Subset.refl _) (cover_list r c)

end YMCS.Marked.Shell
end
