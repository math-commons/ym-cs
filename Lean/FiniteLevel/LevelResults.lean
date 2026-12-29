import LevelCommon
/-!
# What the same signed family implies at the level selected by the joint measurements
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


open YMCS.Marked.InfiniteBox
variable {o : ℕ+}

theorem Family.result (p : Family B l k) (i : 2 ≤ k)
    (w : slack k ≤ tolerance (2*k)) (z : (B.H:ℝ)^3 ≤ k) :
    Constructed k ∧
    (∀ s, ∀ b : Boxes s, p.profiles s b → Observations B l k s) ∧
    (∀ o : ℕ+, 2 ≤ o.val → ∀ t : Trial o k, t.sees → GapAt k (2*k)) := by
  have u := p.panel.thermal i z w
  exact ⟨u.volume (by omega),fun _ b h => p.all b h i,
    fun _ x t h => Trial.gap u (by omega) x t h⟩

theorem simultaneous (ha : 0 < A) (hd : 0 < δ) (hm : 32 ≤ l.val) :
    ∃ᶠ k : ℕ in atTop, ∃ g : Grid A δ k l.val, 16 ∣ g.scheme.H ∧
      ∀ p : Family g.scheme l k,
        Constructed k ∧
        (p.profiles little (.inl rfl) → Observations g.scheme l k little) ∧
        (∀ o : ℕ+, 2 ≤ o.val → ∀ t : Trial o k, t.sees → GapAt k (2*k)) := by
  apply ((aligned ha hd).and_eventually
    ((grids ha hd (show 1 < l.val by omega)).and covered)).mono
  rintro k ⟨e,g,w⟩
  refine ⟨g,e,fun p => ?_⟩
  obtain ⟨z,x,y⟩ := p.result g.level w g.volume
  exact ⟨z,x little (.inl rfl),y⟩

#print axioms Family.result
#print axioms simultaneous

end YMCS.Level
