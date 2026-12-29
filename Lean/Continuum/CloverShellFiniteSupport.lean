import CloverShellHalo
import CloverShellSaving
/-! The local conditional replacement increases the exceptional set of translates by at most sixteen. -/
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

def confined (A : Finset (Site N)) (f : Field N → ℂ) :=
  ∀ v : Site N, v ∉ A → Detached {v} f

lemma slide_refresh (x v : Site N) (U V : Field N) :
    slide v (refresh {x} U V) = refresh {x-v} (slide v U) (slide v V) := by
  funext a
  have q : addr v a.1 = x ↔ a.1 = x-v := eq_sub_iff_add_eq.symm
  simp only [slide,refresh,Set.mem_singleton_iff,q]

def overlaps (x : Site N) (A : Finset (Site N)) :=
  (A ∪ halo x).image fun y => x-y

lemma overlaps_card (x : Site N) (A : Finset (Site N)) : (overlaps x A).card ≤ A.card + 16 :=
  card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add_left (halo_size x) _))

lemma few_singleton {A : Finset (Site N)} (h : confined A f) (β : ℝ) (x : Site N) :
    Few {x} (overlaps x A) (fun U => f U - relax {x} β f U) := by
  intro v y U V
  have e : x-v ∉ A ∪ halo x :=
    fun q => y (mem_image.mpr ⟨x-v,q,by abel⟩)
  rw [mem_union,not_or] at e
  have a := h _ e.1
  have b := relax_away (no_shared e.2) β a
  simp only [push,slide_refresh,a _ _,b _ _]

end YMCS.Marked.Shell
end
