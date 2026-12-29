import CloverShellFiniteSupport
/-! The local torus clover at any site depends on at most 343 starting vertices. -/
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

def footprint (x : Site N) := univ.image (fun w : Tile => offset x (centerOffset w))

lemma footprint_size (x : Site N) : (footprint x).card ≤ 343 := by
  refine card_image_le.trans ?_
  simp [Tile,Axis]

def extractLinks (c : Fin n → Site N) (U : Field N) : Tiles n :=
  fun a => U (atlas c a.1,a.2)

lemma paste_extract (c : Fin n → Site N) (U : Field N) :
    paste c (extractLinks c U) U = U := by
  funext a
  unfold paste
  split
  · next h => simp only [extractLinks,h.choose_spec]
  rfl

lemma confined_Y (w : Wide N) (β : ℝ) (x : Site N) (p : Label) :
    confined (footprint x) (fun U => Y β U x p) := by
  let c : Fin 1 → Site N := fun _ => x
  have t (U : Field N) : Y β U x p = (β:ℂ) * feature 0 p (extractLinks c U) := by
    have d := chart (tile_single w x) (extractLinks c U) U 0 β p
    rw [paste_extract] at d
    exact d
  intro v h U V
  have d : extractLinks c (refresh {v} U V) = extractLinks c U := by
    funext i
    have a : atlas c i.1 ≠ v :=
      fun b => h (mem_image.mpr ⟨i.1.2,mem_univ _,b⟩)
    simp only [extractLinks,refresh,Set.mem_singleton_iff,if_neg a]
  simp only [t,d]

end YMCS.Marked.Shell
end
