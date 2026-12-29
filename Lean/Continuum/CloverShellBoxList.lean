import CloverShellBoxCollar
/-! Use one cluster per mark, allowing arbitrary overlaps or coincidences. -/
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

def patchList (r : ℕ) (c : Fin n → Site N) :=
  univ.biUnion fun i => patchBox r (c i)

lemma list_mem : y ∈ patchList r c ↔ ∃ i, y ∈ patchBox r (c i) := by
  simp [patchList]

lemma list_size (r : ℕ) (c : Fin n → Site N) :
    (patchList r c).card ≤ n * (2*r+1)^3 := by
  refine card_biUnion_le.trans ((sum_le_sum fun j _ => patch_size r (c j)).trans ?_)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]

lemma list_incl (t : r ≤ s) (c : Fin n → Site N) : patchList r c ⊆ patchList s c := by
  intro z h
  obtain ⟨i,d⟩ := list_mem.mp h
  exact list_mem.mpr ⟨i,box_mono t _ d⟩

lemma printed (c : Fin n → Site N) : printSet c ⊆ patchList 3 c := by
  intro z h
  obtain ⟨i,_,d⟩ := mem_biUnion.mp h
  exact list_mem.mpr ⟨i,footprint_box _ d⟩

lemma list_collar (r : ℕ) (c : Fin n → Site N) :
    wings (patchList r c) ⊆ patchList (r+2) c := by
  intro z y
  obtain ⟨x,h,e⟩ := mem_biUnion.mp y
  obtain ⟨i,d⟩ := list_mem.mp h
  exact list_mem.mpr ⟨i,box_nest d (halo_box x e)⟩

lemma cover_list (r : ℕ) (c : Fin n → Site N) :
    printSet c ∪ wings (patchList r c) ⊆ patchList (r+3) c :=
  union_subset ((printed _).trans (list_incl (by omega) _))
    ((list_collar _ _).trans (list_incl (by omega) _))

end YMCS.Marked.Shell
end
