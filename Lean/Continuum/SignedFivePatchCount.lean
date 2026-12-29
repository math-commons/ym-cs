import SignedFiveAbundant
/-! Each actual failed site accounts for at most one translate for each possible offset. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {η K : ℝ}

lemma alarm_site (U : Field N) (x : Site N) (p : slide x U ∈ alarm N b t) :
    ∃ i : Slots b, atSlot N i + x ∈ violations t U := by
  obtain ⟨i,a⟩ := Set.mem_iUnion.mp p
  obtain ⟨j,g⟩ := Set.mem_iUnion.mp a
  refine ⟨i,(mem_violations U _).mpr ⟨j,?_⟩⟩
  change t < Vacuum.defect (Torus.face (slide x U) (atSlot N i) (j+1) (j+2)) at g
  rw [face_slide] at g
  exact g

lemma patch_count (U : Field N) (h : ∀ x ∈ S, slide x U ∈ alarm N b t) :
    S.card ≤ (violations t U).card * Fintype.card (Slots b) := by
  let B := (violations t U) ×ˢ (univ : Finset (Slots b))
  let g := fun y : Site N × Slots b => y.1 - atSlot N y.2
  have s : S ⊆ B.image g := by
    intro x v
    obtain ⟨i,a⟩ := alarm_site U _ (h x v)
    exact mem_image.mpr ⟨(atSlot N i + x,i),mem_product.mpr ⟨a,mem_univ _⟩,add_sub_cancel_left _ _⟩
  refine (card_le_card s).trans (card_image_le.trans_eq ?_)
  rw [show B = _ ×ˢ _ from rfl,card_product,card_univ]

lemma patch_rate (U : Field N) (h : ∀ x ∈ S, slide x U ∈ alarm N b t)
    (e : 0 < b) (z : η*β ≤ S.card) :
    η/(Fintype.card (Slots b):ℝ)*β ≤ (violations t U).card := by
  letI : NeZero b := ⟨e.ne'⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact z.trans (by exact_mod_cast patch_count U h)

end YMCS.Marked.Shell.LocalPhase
end
