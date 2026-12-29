import LevelClover
/-!
# A simultaneous finite-level criterion with independent physical radii
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
variable {l : ℕ+}


open YMCS.Marked.InfiniteBox

theorem joint (ha : 0 < A) (hd : 0 < δ) (hm : 1 < m) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ᶠ k : ℕ in atTop, ∃ g : Grid A δ k m,
       (Panels g.scheme k → Constructed k) ∧
       ∀ r : ℝ, 0 < r → ∃ t : Trial l k, t.free.size ≤ r ∧
         (Panels g.scheme k → t.sees → GapAt k (2*k)) := by
  obtain ⟨L,h⟩ := Trial.choose
  refine ⟨L,fun l e p q => ?_⟩
  filter_upwards [whenever ha hd hm] with k t
  obtain ⟨g,z⟩ := t
  refine ⟨g,fun a => (z a).2,fun r w => ?_⟩
  obtain ⟨u,s⟩ := h l e p q k r w
  exact ⟨u,s,fun a b => Trial.gap (z a).1 (by have := g.level; omega) (by omega) u b⟩

theorem level (ha : 0 < A) (hd : 0 < δ) (hm : 1 < m) (hl : 2 ≤ l.val)
    (h : ∃ᶠ k : ℕ in atTop, ∃ g : Grid A δ k m, Panels g.scheme k ∧
      ∃ t : Trial l k, t.sees) :
    ∃ᶠ k : ℕ in atTop, GapAt k (2*k) := by
  apply (h.and_eventually (whenever ha hd hm)).mono
  rintro k ⟨⟨g,x,t,u⟩,_,p⟩
  exact Trial.gap (p x).1 (by have := g.level; omega) hl t u

theorem finite (ha : 0 < A) (hd : 0 < δ) (hm : 1 < m) (hl : 2 ≤ l.val)
    (h : ∃ᶠ k : ℕ in atTop, ∃ g : Grid A δ k m, Panels g.scheme k ∧
      ∃ t : Trial l k, t.sees) :
    ∃ k, 0 < k ∧ GapAt k (2*k) :=
  ((level ha hd hm hl h).and_eventually (eventually_gt_atTop 0)).exists.imp
    fun _ => And.symm

#print axioms joint
#print axioms level
#print axioms finite

end YMCS.Level
