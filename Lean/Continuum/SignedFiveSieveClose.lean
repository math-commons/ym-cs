import SignedFiveSieveStep
/-! Absorb all unexpanded factors by induction on the number of remaining tests. -/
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


variable {ι : Type} {d : ℕ} {r' K : ℝ} {s : Finset ι} {φ : Finset ι → Finset ι → ℂ}

lemma Truncated.bound (p : Truncated φ d K r') (A B : Finset ι) (a : A.Nonempty)
    (t : A.card ≤ d) (h : Disjoint A B) (u : cheap B r') :
    ‖φ A B‖ ≤ allowance K r' A B := by
  have z := p.price
  have w := p.small
  induction B using Finset.induction_on generalizing A with
  | empty => simpa [allowance] using p.free A a t
  | @insert x B g ih =>
    by_cases y : A.card = d
    · refine (p.last A _ y h).trans ?_
      rw [← y,allowance]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
    have e := disjoint_insert_right.mp h
    have v := u.fewer w (subset_insert x B)
    rw [p.split A B x e.1 g]
    refine (norm_sub_le _ _).trans ?_
    rw [← allowance_step A B e.1 g]
    refine add_le_add (ih A a t e.2 v) ?_
    exact (ih _ (insert_nonempty _ _) (by rw [card_insert_of_notMem e.1]; omega)
      (disjoint_insert_left.mpr ⟨g,e.2⟩) v).trans (allowance_ceiling z w _ v)

theorem Truncated.remove (p : Truncated φ d K r') (a : 0 < d) (B : Finset ι)
    (u : cheap B r') : ‖φ ∅ ∅ - φ ∅ B‖ ≤ 2*B.card*K*r' := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B g ih =>
    have v := u.fewer p.small (subset_insert x B)
    rw [p.split ∅ B x (notMem_empty _) g,show ∀ A B C : ℂ, A-(B-C)=A-B+C by intros; ring]
    refine (norm_add_le _ _).trans ?_
    have e := (p.bound {x} B (singleton_nonempty x) (by rw [card_singleton]; exact a)
      (disjoint_singleton_left.mpr g) v).trans (allowance_ceiling p.price p.small _ v)
    refine (add_le_add (ih v) e).trans_eq ?_
    rw [card_insert_of_notMem g,card_singleton,pow_one,Nat.cast_add,Nat.cast_one]
    ring

end YMCS.Marked.Shell.LocalPhase
end
