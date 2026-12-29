import LevelPatchMaximum
/-!
# From deterministic local improvement to a rare peak estimate for genuine Haar integrals
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}

open YMCS.Contour Slice Cells Forest
open SiteCut (Place mark mark_cont)
open scoped ENNReal
namespace Patch
variable {u c p w : ℝ} {L : Finset (Place N)}


/-- The charged links depend on the peak location only. The replacement
center is allowed to depend on the entire configuration. -/
def Saves (S : Set (Field N)) (I : Laws N) (m : ℕ) (w c : ℝ) :=
  ∀ e : Place N, ∃ L : Finset (Place N), L.card ≤ m ∧
    ∀ U ∈ S ∩ top e, 0 < ‖I.a U‖ → ∃ W : Field N,
      ∀ V : Field N, (∀ i ∉ L, V i = U i) →
        (∀ i ∈ L, defect (V i * (W i)⁻¹) ≤ w^2) → c*‖I.a U‖ ≤ ‖I.a V‖

variable {I : Laws N}

theorem Saves.one (s : Saves S I m w c) (x : MeasurableSet S) (b : 0 ≤ c)
    (e : Place N) :
    smallMass (w^2) ^ m * c * (∫ U, item S I e U ∂prior N) ≤ I.mass := by
  obtain ⟨L,k,h⟩ := s e
  have y : 0 ≤ smallMass (w^2) := measureReal_nonneg
  apply replace (L:=L) I.ia.norm (item_int x I e) (fun _ => norm_nonneg _) _ (pow_nonneg y m) b
  intro U a
  have v : U ∈ S ∩ top e := by
    by_contra u
    simp [item,u] at a
  rw [item,Set.indicator_of_mem v] at a
  obtain ⟨W,t⟩ := h U v a
  obtain ⟨i,j⟩ := neighborhood L (w^2) W
  refine ⟨_,i,?_,?_⟩
  · rw [j]
    exact pow_le_pow_of_le_one y measureReal_le_one k
  intro V z
  rw [item,Set.indicator_of_mem v]
  apply t
  · intro i hi
    simp [refresh,hi]
  intro i hi
  simpa only [refresh,hi,↓reduceIte] using covers z hi

theorem Saves.bound (s : Saves S I m w c) (x : MeasurableSet S)
    (a : 0 < w) (d : w ≤ 1) (b : 0 < c) :
    (∫ U, S.indicator (fun V => ‖I.a V‖) U ∂prior N) ≤
      Fintype.card (Place N) / (smallMass (w^2)^m * c) * I.mass :=
  peaks (item_int x I) (I.ia.norm.indicator x) (sum_items S I)
    (mul_pos (price a d m) b) (s.one x b.le)

end Patch

#print axioms Patch.Saves.one
#print axioms Patch.Saves.bound

end YMCS.Level
