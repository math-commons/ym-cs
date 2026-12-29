import CloverShellBoxAlgebra
/-! A two-link enlargement contains the full interaction collar of any such box. -/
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

lemma box_step (x : Site N) (i : Axis) : step x i ∈ patchBox 1 x := by
  have t : small 0 0 := by intro j; simp
  refine mem_box.mpr ⟨inc 0 i,inc_small t i,?_⟩
  rw [← inc_eq,offset_zero]

lemma box_back (x : Site N) (i : Axis) : x - Pi.single i 1 ∈ patchBox 1 x := by
  have t : small 0 0 := by intro j; simp
  refine mem_box.mpr ⟨dec 0 i true,dec_small t i true,?_⟩
  rw [← dec_eq,offset_zero]
  rfl

lemma halo_box (x : Site N) : halo x ⊆ patchBox 2 x := by
  intro y h
  obtain ⟨z,t,d⟩ := mem_biUnion.mp h
  have a : z ∈ patchBox 1 x := by
    rcases mem_insert.mp t with rfl|e
    · exact box_center _ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact box_back _ _
  refine box_nest (s:=1) a ?_
  rcases mem_insert.mp d with rfl|e
  · exact box_center _ _
  obtain ⟨i,_,rfl⟩ := mem_image.mp e
  exact box_step _ _

lemma footprint_box (x : Site N) : footprint x ⊆ patchBox 3 x := by
  intro y h
  obtain ⟨t,_,rfl⟩ := mem_image.mp h
  refine mem_box.mpr ⟨centerOffset t,?_,rfl⟩
  intro i
  have := (t i).isLt
  rw [centerOffset,abs_le]
  omega

end YMCS.Marked.Shell
end
