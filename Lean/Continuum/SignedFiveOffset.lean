import SignedFiveFirst
import CloverShellLayoutGroupedStrand
/-! Move the energy test to its occupied cell, even when several supports overlap. -/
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

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}

def plusSlot {a : Index} (h : ∀ d, a d+m ≤ r) (x : Slots m) : Slots r :=
  fun d => ⟨(x d).val + a d, by have := h d; omega⟩

lemma plus_inj {a : Index} (h : ∀ d, a d+m ≤ r) : Function.Injective (plusSlot h) := by
  intro x y e
  exact funext fun d => Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun e d)))

lemma step_cost (U : Field N) {a : Index} (h : ∀ d, a d+m ≤ r) :
    cost m (slide (locate N a) U) ≤ cost r U := by
  have s (x : Slots m) : addr (locate N a) (atSlot N x) = atSlot N (plusSlot h x) := by
    change atSlot N x + locate N a = _
    funext j
    simp [atSlot,locate,plusSlot]
  have e : cost m (slide (locate N a) U) = ∑ x : Slots m, pointCost U (atSlot N (plusSlot h x)) := by
    simp only [cost,pointCost,face_slide,s]
  rw [e]
  let Y := fun j : Slots r => pointCost U (atSlot N j)
  change (∑ x : Slots m, Y (plusSlot h x)) ≤ _
  rw [← sum_image (plus_inj h).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => point_pos _ _)

lemma shifted_bill (b : Spends r i m v f) {a : Index} (h : ∀ d, a d+m ≤ r+1) :
    Spends r i (r+1) v (carried a f) := by
  intro U e
  change f.f (Unpaired.travel a (input U)) ≠ 0 at e
  rw [travel_field] at e
  exact (b _ e).trans (step_cost U h)

lemma group_bill (w : 0 < n) {S : Finset (Fin n)} (q : S.Nonempty)
    (l : ∀ j, 0 ≤ t j) (b : ∀ j, Spends r i m (t j) (s j)) :
    Spends r i m (∑ j ∈ S, t j/n) (together S s) := by
  obtain ⟨j,y,z⟩ := exists_max_image S t q
  intro U e
  have d : (s j).f (input U) ≠ 0 := fun p => e (prod_eq_zero y p)
  refine le_trans ?_ (b j U d)
  rw [← sum_div,div_le_iff₀ (by positivity),mul_comm]
  refine (sum_le_sum z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ n by
    simpa using card_le_univ S)) (l _)

end YMCS.Marked.Shell.LocalPhase
end
