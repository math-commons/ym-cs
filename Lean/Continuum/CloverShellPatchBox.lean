import CloverShellOptGlobal
/-! Periodic coordinate boxes with exact counting when narrow and an upper bound even when they wrap around. -/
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

abbrev Code (r : ℕ) := Axis → Fin (2*r+1)

def decodeBox (r : ℕ) (t : Code r) (i : Axis) : ℤ := (t i).val - (r:ℤ)
def encodeBox (b : Axis → ℤ) (h : small r b) (i : Axis) : Fin (2*r+1) :=
  ⟨(b i + r).toNat,by have := abs_le.mp (h i); omega⟩

lemma decode_small (r : ℕ) (t : Code r) : small r (decodeBox r t) := by
  intro i
  rw [abs_le,decodeBox]
  have := (t i).isLt
  omega

lemma encode_decode (h : small r b) : decodeBox r (encodeBox b h) = b := by
  funext i
  have := abs_le.mp (h i)
  simp only [decodeBox,encodeBox]
  omega

def patchBox (r : ℕ) (x : Site N) :=
  univ.image (fun t : Code r => offset x (decodeBox r t))

lemma mem_box : y ∈ patchBox r x ↔ ∃ b, small r b ∧ offset x b = y := by
  constructor
  · intro h
    obtain ⟨t,_,d⟩ := mem_image.mp h
    exact ⟨_,decode_small r t,d⟩
  rintro ⟨b,h,d⟩
  exact mem_image.mpr ⟨encodeBox b h,mem_univ _,by rwa [encode_decode]⟩

lemma patch_size (r : ℕ) (x : Site N) : (patchBox r x).card ≤ (2*r+1)^3 := by
  refine card_image_le.trans ?_
  simp [Code,Axis]

lemma box_mono (j : r ≤ s) (x : Site N) : patchBox r x ⊆ patchBox s x := by
  intro y h
  obtain ⟨b,t,d⟩ := mem_box.mp h
  exact mem_box.mpr ⟨b,small_up t (by exact_mod_cast j),d⟩

end YMCS.Marked.Shell
end
