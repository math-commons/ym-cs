import LevelEndpoints
/-!
# One terminal scale and one fixed integer through the infinite-volume implication
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open YMCS.Marked.InfiniteBox
variable {B : Schedule}

def Panels (B : Schedule) (k : ℕ) :=
  ∃ᶠ j in atTop, ∃ G a, Panel B k j G a

theorem Panels.thermal (h : Panels B k) (i : 2 ≤ k)
    (size : (B.H:ℝ)^3 ≤ k) (w : slack k ≤ tolerance (2*k)) :
    Signal.Thermal B k (2*k) := by
  refine h.mono ?_
  rintro j ⟨G,a,p⟩
  refine ⟨G,(p.both i).2,fun s x => ?_,fun s b => (p.traces s b).close i w⟩
  exact ⟨(p.cells s x).1.read i size w (.inr (.inr x)),
    (p.cells s x).2.read i size w (.inr (.inl rfl))⟩

theorem whenever (ha : 0 < A) (hd : 0 < δ) (hm : 1 < m) :
    ∀ᶠ k : ℕ in atTop, ∃ g : Grid A δ k m, Panels g.scheme k →
      Signal.Thermal g.scheme k (2*k) ∧ Constructed k := by
  filter_upwards [grids ha hd hm,covered] with k g w
  refine ⟨g,fun h => ?_⟩
  have thermal := h.thermal g.level g.volume w
  exact ⟨thermal,thermal.volume (by have := g.level; omega)⟩

theorem fixed (ha : 0 < A) (hd : 0 < δ) (hm : 1 < m)
    (h : ∃ᶠ k : ℕ in atTop, ∃ g : Grid A δ k m, Panels g.scheme k) :
    ∃ᶠ k : ℕ in atTop, Constructed k := by
  apply (h.and_eventually (whenever ha hd hm)).mono
  rintro k ⟨⟨g,p⟩,_,t⟩
  exact (t p).2

#print axioms Panels.thermal
#print axioms whenever
#print axioms fixed

end YMCS.Level
