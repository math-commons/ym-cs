import SignedFiveBalance
/-! Cut at the shortest initial interval with enough length to contain its own marks. -/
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


variable {ι : Type} {S A B : Finset ι} {u : ι → ℕ} {w s d y a b n j : ℕ}

lemma earlier {a : ι} (x : a ∈ S) (y : u a < b) :
    (early S u (u a)).card+1 ≤ (early S u b).card := by
  have q : early S u (u a) ⊂ early S u b := by
    refine ⟨fun z v => ?_,fun e => ?_⟩
    · obtain ⟨g,t⟩ := mem_filter.mp v
      exact mem_filter.mpr ⟨g,t.trans y⟩
    exact lt_irrefl _ (mem_filter.mp (e (show a ∈ early S u b from mem_filter.mpr ⟨x,y⟩))).2
  exact card_lt_card q

lemma early_le (S : Finset ι) (u : ι → ℕ) (x y : ℕ) (h : x ≤ y) :
    (early S u x).card ≤ (early S u y).card := by
  refine card_le_card fun z v => ?_
  obtain ⟨b,t⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨b,t.trans_le h⟩

def covers (S : Finset ι) (u : ι → ℕ) (w b : ℕ) :=
  0 < b ∧ w*(early S u b).card ≤ b

theorem choose_cut (e₀ : 0 < w) (p : 0 < d) (v : w*S.card ≤ d) :
    ∃ b, 0 < b ∧ b ≤ d ∧ w*(early S u b).card ≤ b ∧
      (∀ a ∈ early S u b, u a+w ≤ b) ∧
      ((early S u b) = ∅ ∨ b = w*(early S u b).card) := by
  have a : ∃ b, covers S u w b :=
    ⟨d,p,(Nat.mul_le_mul_left w (card_le_card (filter_subset _ _))).trans v⟩
  let k := Nat.find a
  have z : covers S u w k := Nat.find_spec a
  have l (x : ℕ) (h : 0 < x) (y : x < k) : x < w*(early S u x).card :=
    lt_of_not_ge fun e => Nat.find_min a y ⟨h,e⟩
  have b : k ≤ d := Nat.find_min' a
    ⟨p,(Nat.mul_le_mul_left w (card_le_card (filter_subset _ _))).trans v⟩
  obtain ⟨g,t⟩ := z
  refine ⟨k,g,b,t,?_,?_⟩
  · intro x u₀
    obtain ⟨m,n⟩ := mem_filter.mp u₀
    have y := Nat.mul_le_mul_left w (earlier m n)
    rw [Nat.mul_add,Nat.mul_one] at y
    by_cases e : 0 < u x
    · have h := l _ e n
      omega
    omega
  by_cases e : early S u k = ∅
  · exact .inl e
  right
  have h := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have r := Nat.mul_pos e₀ h
  by_cases j : 1 < k
  · have n := l (k-1) (by omega) (by omega)
    have o := Nat.mul_le_mul_left w (early_le S u (k-1) k (by omega))
    omega
  omega

end YMCS.Marked.Shell.LocalPhase
end
