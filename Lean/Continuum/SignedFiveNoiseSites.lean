import SignedFiveSeats
/-! One exceptional noise link affects the tests at no more than four base points. -/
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

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

def rough (W : Field M) (ρ : ℝ) :=
  univ.filter (fun e => ρ < Vacuum.defect (W e))

def affected (W : Field M) (ρ : ℝ) :=
  (rough W ρ).image Prod.fst ∪
    ((rough W ρ) ×ˢ (univ : Finset Axis)).image (fun a => a.1.1 - Pi.single a.2 1)

lemma affected_count (W : Field M) (ρ : ℝ) :
    (affected W ρ).card ≤ 4*(rough W ρ).card := by
  refine (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product,card_univ,show Fintype.card Axis = 3 from rfl]
  omega

def clipField (W : Field M) (ρ : ℝ) : Field M :=
  fun e => if ρ < Vacuum.defect (W e) then 1 else W e

lemma clip_quiet (W : Field M) (p : 0 ≤ ρ) : quiet (clipField W ρ) ρ := by
  intro e
  rw [clipField]
  split
  · have d : Vacuum.defect 1 = 0 := by norm_num [Vacuum.defect,Matrix.trace_fin_two]
    exact d.le.trans p
  next g => exact le_of_not_gt g

lemma clip_away (h : z ∉ affected W ρ) (i : Axis) : clipField W ρ (z,i) = W (z,i) := by
  refine if_neg fun e => h (mem_union_left _ ?_)
  exact mem_image.mpr ⟨(z,i),mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

lemma clip_next (h : z ∉ affected W ρ) (i j : Axis) :
    clipField W ρ (Torus.step z i,j) = W (Torus.step z i,j) := by
  refine if_neg fun e => h (mem_union_right _ ?_)
  exact mem_image.mpr ⟨((Torus.step z i,j),i),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,e⟩,mem_univ _⟩,add_sub_cancel_right _ _⟩

end YMCS.Marked.Shell.LocalPhase
end
