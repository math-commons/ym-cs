import CloverShellBoxPairs
/-! Exact cardinality of a periodic box fitting in the three periods and a uniform bound on the sites visible to a whole window. -/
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

lemma patch_inj (h : Tall (2*r+1) N) (x : Site N) :
    Function.Injective (fun s => offset x (decodeBox r s)) := by
  intro s t e
  funext i
  have a := congrFun e i
  simp only [offset,decodeBox,add_right_inj] at a
  have b := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp a
  have d : ((N i).val : ℤ) ∣ ((t i).val:ℤ) - (s i).val := by
    convert b using 1
    ring
  have g := h i
  apply Fin.ext
  by_contra q
  rcases lt_or_gt_of_ne q with a|a
  · have y := Int.le_of_dvd (show 0 < ((t i).val:ℤ) - (s i).val by omega) d
    omega
  have y := Int.le_of_dvd (show 0 < -(((t i).val:ℤ) - (s i).val) by omega)
    (dvd_neg.mpr d)
  omega

lemma patch_size_exact (h : Tall (2*r+1) N) (x : Site N) :
    (patchBox r x).card = (2*r+1)^3 := by
  rw [patchBox,card_image_of_injective _ (patch_inj h x)]
  simp [Code,Axis]

lemma patch_nonempty (r : ℕ) (x : Site N) : (patchBox r x).Nonempty :=
  ⟨x,box_center _ _⟩

theorem visible_in (a : Q ⊆ patchList r c) (t : ℕ) :
    spreadSites (patchBox t 0) Q ⊆ (patchList (r+t) c : Set (Site N)) := by
  rintro z ⟨v,h,x,y,rfl⟩
  obtain ⟨i,d⟩ := list_mem.mp (a y)
  have j := box_add d h
  rw [add_zero] at j
  exact list_mem.mpr ⟨i,j⟩

theorem fee_visible (g : 0 ≤ β) (k : ℤ) (a : Q ⊆ patchList r c) (t : ℕ)
    (W : Finset (Site N)) :
    localFee (patchBox t 0) W Q β k ≤ visibleCost (patchList (r+t) c) β k - 1 :=
  (fee_le _ _ _ g k).trans (sub_le_sub (mass_mono
    (Set.compl_subset_compl.mpr (visible_in a t)) β k) le_rfl)

end YMCS.Marked.Shell
end
