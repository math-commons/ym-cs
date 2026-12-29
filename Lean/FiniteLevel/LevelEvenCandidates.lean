import LevelCapSpeed
import LevelResults
/-!
# Infinite alignment, paid initial comparison and the remaining conditional implications
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open YMCS.Torus SiteCut SiteCut.Positive
variable {B : Schedule} {s : Shape3} {r : ℝ}


open YMCS.Marked.InfiniteBox
variable {l : ℕ+} {σ : ℝ}

def Ready (g : Grid A δ k m) (r σ : ℝ) :=
  Even k ∧ 16 ∣ g.scheme.H ∧
  9 * log (k:ℝ) ≤ speed g σ ∧ 0 < speed g σ ∧
  ∀ s, faces s ≤ 648 → ∀ j,
    ∀ S : Set (Field (site g.scheme s j)), MeasurableSet S →
      small (site g.scheme s j) r ⊆ S →
      Captured (betaAt g.scheme j) k (4*(σ*betaAt g.scheme j)) S

theorem candidates (ha : 0 < A) (hd : 0 < δ) (hm : 32 ≤ l.val)
    (hr : 0 < r) (b : π*δ ≤ 1) (w : π*δ ≤ allowance r)
    (p : 0 < σ) (a : 32*σ ≤ r) :
    ∃ᶠ k : ℕ in atTop, ∃ g : Grid A δ k l.val, Ready g r σ ∧
      ∀ f : Family g.scheme l k,
        Constructed k ∧
        (f.profiles little (.inl rfl) → Observations g.scheme l k little) ∧
        (∀ o : ℕ+, 2 ≤ o.val → ∀ t : Trial o k, t.sees → GapAt k (2*k)) := by
  apply ((aligned_even ha hd).and_eventually
    ((grids ha hd (show 1 < l.val by omega)).and (covered.and
      ((initial_range (A:=A) (m:=l.val) hr b w).and
        (speed_late (A:=A) (m:=l.val) p b w 0))))).mono
  rintro k ⟨⟨e,d⟩,g,f,u,t⟩
  have m : 16 ∣ g.scheme.H := d
  have n := g.scheme.many
  obtain ⟨v,z⟩ := speed_price g p a
  refine ⟨g,⟨e,m,by simpa using t g,v,?_⟩,fun F => ?_⟩
  · intro s y j S h i
    rw [← speed_initial]
    exact u e g (by omega) s y j S h i _ v.le z
  obtain ⟨x,y,q⟩ := F.result g.level f g.volume
  exact ⟨x,y little (.inl rfl),q⟩

#print axioms candidates

end YMCS.Level
