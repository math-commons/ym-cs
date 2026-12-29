import SignedFiveLiftPath
import SignedFiveNoiseSites
/-! Each high-noise edge spoils at most the number of slots in a fixed cube. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

def volumeSlots (r : ℕ) := Fintype.card (Slots (2*r+1))

def touched (r : ℕ) (W : Field M) (ρ : ℝ) : Finset (Site M) :=
  ((rough W ρ) ×ˢ (univ : Finset (Slots (2*r+1)))).image
    (fun a => a.1.1 + (fun i => (r:ZMod (M i).val)) - atSlot M a.2)

lemma touched_cost (r : ℕ) (W : Field M) (ρ : ℝ) :
    (touched r W ρ).card ≤ volumeSlots r * (rough W ρ).card := by
  refine card_image_le.trans ?_
  rw [card_product,card_univ,mul_comm,volumeSlots]

lemma touched_quiet (r : ℕ) (a : quiet W ρ) : touched r W ρ = ∅ := by
  have e : rough W ρ = ∅ := filter_eq_empty_iff.mpr fun i _ => not_lt.mpr (a i)
  simp [touched,e]

lemma untouched {x : Site M} (h : x ∉ touched r W ρ) :
    Alike x r (clipField W ρ) W := by
  intro y a i
  refine if_neg fun e => h ?_
  obtain ⟨u,g⟩ := a.cover.slot
  refine mem_image.mpr ⟨((y,i),u),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,e⟩,mem_univ _⟩,?_⟩
  change y + ((fun i => (r:ZMod (M i).val)) - x) = atSlot M u at g
  rw [← g]
  abel

end YMCS.Marked.Shell.LocalPhase
end
