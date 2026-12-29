import CloverShellSparse
/-! A single starting vertex shares plaquettes with at most sixteen possible starting vertices, on every periodic grid. -/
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

def roots (x : Site N) := insert x (univ.image fun i : Axis => x - Pi.single i 1)
def heads (x : Site N) := insert x (univ.image fun i : Axis => step x i)
def halo (x : Site N) := (roots x).biUnion heads

lemma roots_size (x : Site N) : (roots x).card ≤ 4 := by
  refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans ?_)
  simp [Axis]

lemma heads_size (x : Site N) : (heads x).card ≤ 4 := by
  refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans ?_)
  simp [Axis]

lemma halo_size (x : Site N) : (halo x).card ≤ 16 := by
  refine card_biUnion_le.trans ((sum_le_sum fun j _ => heads_size j).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right 4 (roots_size x)

lemma no_shared (q : v ∉ halo x) : Isolated {x} {v} := by
  intro z i j
  by_cases h : z ∈ roots x
  · right
    have n : v ∉ heads z := fun t => q (mem_biUnion.mpr ⟨z,h,t⟩)
    have d (a : Axis) : step z a ≠ v :=
      fun u => n (mem_insert_of_mem (mem_image.mpr ⟨a,mem_univ _,u⟩))
    exact ⟨fun f => n (mem_insert.mpr (.inl (Eq.symm f))),d i,d j⟩
  left
  have d (a : Axis) : step z a ≠ x := by
    intro f
    have y : x - Pi.single a 1 = z := by rw [← f,step,add_sub_cancel_right]
    exact h (mem_insert_of_mem (mem_image.mpr ⟨a,mem_univ _,y⟩))
  exact ⟨fun f => h (mem_insert.mpr (.inl f)),d i,d j⟩

end YMCS.Marked.Shell
end
