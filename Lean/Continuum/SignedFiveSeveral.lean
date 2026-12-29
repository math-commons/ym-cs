import SignedFiveSingle
/-! Telescope independent changes of each mark before taking norms. -/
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
variable {A : Fin n → Field N → ℂ}

variable {D : Fin n → Field N → ℂ}

def mixing (A D : Fin n → Field N → ℂ) (S : Finset (Fin n)) :=
  fun j => if j ∈ S then D j else A j

lemma telescope (A D : Fin n → Field N → ℂ) (z : (Fin n → Field N → ℂ) → ℂ)
    (d : ∀ S : Finset (Fin n), ∀ p ∉ S, ‖z (mixing A D S) - z (mixing A D (insert p S))‖ ≤ C) :
    ‖z A - z D‖ ≤ n*C := by
  have b (s : Finset (Fin n)) : ‖z A - z (mixing A D s)‖ ≤ s.card*C := by
    induction s using Finset.induction_on with
    | empty =>
      have e : mixing A D ∅ = A := by funext j; simp [mixing]
      simp [e]
    | @insert j S h ih =>
      rw [card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (z (mixing A D S)) _).trans
        (add_le_add ih (d S j h))
  have e : mixing A D univ = D := by funext j; simp [mixing]
  simpa only [e,card_univ,Fintype.card_fin] using b univ

lemma mix_box (h : ∀ j, Box 7 (A j)) (g : ∀ j, Box 7 (D j)) (S : Finset (Fin n)) (j : Fin n) :
    Box 7 (mixing A D S j) := by
  unfold mixing
  split
  · exact g j
  exact h j

lemma Products.replace (q : Products β k N n B) (x : Fin n → Site N)
    (h : ∀ j, Box 7 (A j)) (g : ∀ j, Box 7 (D j))
    (d : ∀ j, Box 7 (A j - D j)) (a : ∀ j, Rare 6 v (A j - D j)) (l : 0 ≤ v) :
    ‖expectation β k (scatter x A) - expectation β k (scatter x D)‖ ≤
      n * jointPrice n B β v := by
  refine telescope A D (fun F => expectation β k (scatter x F)) fun S p u => ?_
  refine q.alter x p (mix_box h g S) (mix_box h g (insert p S)) ?_ ?_ ?_ l
  · intro j e
    simp [mixing,e]
  · simpa [mixing,u] using d p
  simpa [mixing,u] using a p

end YMCS.Marked.Shell.LocalPhase
end
