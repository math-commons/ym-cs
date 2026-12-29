import RowFold
/-!
# Extending a marked interval and then folding the whole circle onto it
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Row
variable {m : ℕ} [NeZero m] {h : ℕ}


variable {S : Type} {Q : S → Prop} {P : S → R m → Prop}

theorem spread (l : m = h + h)
    (move : ∀ s, Q s → ∀ z, ∃ t, Q t ∧ ∀ x, P s (phi h true z x) → P t x)
    {s : S} (r : Q s) {x : R m} (a : P s x) : ∃ t, Q t ∧ ∀ y, P t y := by
  have e (n : ℕ) (v : n ≤ h) :
      ∃ (t : S) (z : R m), Q t ∧ ∀ j : ℕ, j < n → P t (z+j) := by
    induction n with
    | zero => exact ⟨s,x,r,fun j b => (Nat.not_lt_zero j b).elim⟩
    | succ n ih =>
      by_cases w : n = 0
      · subst n
        refine ⟨s,x,r,fun j b => ?_⟩
        simpa [show j = 0 by omega] using a
      obtain ⟨t,z,q,u⟩ := ih (by omega)
      obtain ⟨g,b,c⟩ := move t q z
      refine ⟨g,z-1,b,fun j k => c _ ?_⟩
      cases j with
      | zero =>
        simp only [Nat.cast_zero,add_zero,reverse l]
        simpa using u 0 (by omega)
      | succ j =>
        rw [Nat.cast_succ,show z-1+((j:R m)+1)=z+j by abel,forward l z (by omega)]
        exact u j (by omega)
  obtain ⟨t,z,q,u⟩ := e h le_rfl
  obtain ⟨g,b,c⟩ := move t q z
  refine ⟨g,b,fun y => c _ ?_⟩
  simpa only [ZMod.natCast_zmod_val,add_sub_cancel] using u _ (back l z y)

end Row

end SiteCut

#print axioms SiteCut.Row.spread

end FiveBox
end YMCS.Marked.FiniteLevel
