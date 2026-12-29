import CloverShellPatchBox
/-! Sum and difference estimates are valid under periodic identification, including at ties and seams. -/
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

lemma box_center (r : ℕ) (x : Site N) : x ∈ patchBox r x :=
  mem_box.mpr ⟨0,by intro i; simp,offset_zero _⟩

lemma box_add {z : Site N} (a : x ∈ patchBox r u) (d : y ∈ patchBox s z) :
    x+y ∈ patchBox (r+s) (u+z) := by
  obtain ⟨b,t,rfl⟩ := mem_box.mp a
  obtain ⟨e,h,rfl⟩ := mem_box.mp d
  refine mem_box.mpr ⟨b+e,?_,?_⟩
  · intro i
    rw [Pi.add_apply,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (t i) (h i))
  funext i
  simp only [offset,Pi.add_apply,Int.cast_add]
  abel

lemma box_neg (a : x ∈ patchBox r u) : -x ∈ patchBox r (-u) := by
  obtain ⟨b,t,rfl⟩ := mem_box.mp a
  refine mem_box.mpr ⟨-b,?_,?_⟩
  · intro i
    rw [Pi.neg_apply,abs_neg]
    exact t i
  funext i
  simp only [offset,Pi.neg_apply,Int.cast_neg]
  abel

lemma box_sub (a : x ∈ patchBox r u) (d : y ∈ patchBox s v) :
    x-y ∈ patchBox (r+s) (u-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact box_add a (box_neg d)

lemma box_nest (a : x ∈ patchBox r u) (d : y ∈ patchBox s x) :
    y ∈ patchBox (r+s) u := by
  have e : y-x ∈ patchBox s (0 : Site N) := by
    have q := box_sub d (box_center 0 x)
    simpa only [Nat.add_zero,sub_self] using q
  simpa only [add_zero,add_sub_cancel] using box_add a e

end YMCS.Marked.Shell
end
