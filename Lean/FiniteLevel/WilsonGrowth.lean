import WilsonStrip
/-!
# From signed Wilson cuts to arbitrarily many spatial enlargements
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Schedule
variable {B : Schedule} {l j r t m x y : ℕ} {U : Modes}

lemma Cuts.price (v : B.Cuts l j U) (a : 0 < t) (b : 0 < y) (e : Even y) {ε : ℝ} :
    (v.strip a b e).Cheap r ε x ↔ B.rate l j r U t (x*t) y ≤ ε := by
  simp only [Strip.Cheap,rate,max_le_iff]
  constructor
  · intro w
    have f := w true
    have g := w false
    simp only [Cuts.strip,directionD,directionW,one_mul,if_true,Bool.false_eq_true,if_false] at f g
    exact ⟨f,g⟩
  rintro ⟨f,g⟩ u
  cases u <;> simp only [Cuts.strip,directionD,directionW,one_mul,if_true,Bool.false_eq_true,if_false]
  · exact g
  exact f

theorem Cuts.extend (v : B.Cuts l j U) (r : ℕ) : OneSide r (B.rate l j r U) := by
  intro t h p e a ε n s old i u w
  have b := Nat.mul_pos a p
  have k := e.mul_left h
  have q : (v.strip p b k).Window r ε :=
    ⟨n,s,fun x f g => (v.price p b k).mpr (old x f g)⟩
  exact (v.price p b k).mp (q.twice u w)

theorem Cuts.propagate (v : B.Cuts l j U) (a : Fit (B.logs l j) r)
    (h : B.LongSide l j r U) : B.Propagates l j r :=
  ⟨U,seed a v.exchange h,v.extend r⟩

end Schedule

#print axioms Schedule.Cuts.price
#print axioms Schedule.Cuts.extend
#print axioms Schedule.Cuts.propagate

end FiveBox
end YMCS.Marked.FiniteLevel
