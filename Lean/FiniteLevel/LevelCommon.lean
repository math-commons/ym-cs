import LevelSettled
/-!
# A single collection of actual integrals for the plane and for observations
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
variable {ρ : ℝ}

structure Family (B : Schedule) (l : ℕ+) (k : ℕ) where
  rate : ℝ
  price : 0 < rate
  high : 9 * log (k:ℝ) ≤ rate
  same : B.ell = l.val
  growth : 32 ≤ B.ell
  G : ℕ → Logs
  a : ℕ → ℂ
  data : ∀ s, Boxes s → ∀ n, Run B k n s (G n) (a n) rate
  cells : ∃ᶠ n in atTop, ∀ s, Targets s →
    Cell (G n) k B.H big s ∧ Cell (G n) k B.H s big

variable (p : Family B l k)

include p in
theorem Family.panel : Panels B k := by
  refine p.cells.mono fun n h => ⟨p.G n,p.a n,fun s z => (p.data s z n).reading p.high,h⟩

def Family.profiles (s : Shape3) (b : Boxes s) :=
  ∀ᶠ j in atTop, ∃ J : ℕ → Laws (site B s j), Thermal.Coherent J ∧
    ∀ᶠ n in atTop,
      let r := p.data s b (n+j)
      Trail r.chain (exactLaw l B s k j n) (J n) r.rate r.C n

theorem Family.stops (b : Boxes s) (u : p.profiles s b) : Stops B l k s p.rate := by
  refine u.mono ?_
  rintro j ⟨J,c,h⟩
  exact ⟨J,c,h.mono fun n w => ⟨_,_,p.data s b (n+j),w⟩⟩

def Observations (B : Schedule) (l : ℕ+) (k : ℕ) (s : Shape3) :=
  ∀ j, Tendsto (fun n => observedDensity l 1 k n (betaAt B j) (site B s j))
    atTop (𝓝 (observedLimit l 1 k (site B s j) (betaAt B j)))

theorem Family.all (b : Boxes s) (u : p.profiles s b) (i : 2 ≤ k) :
    Observations B l k s :=
  fun j => (p.stops b u).law i p.growth p.same j p.price

theorem Family.together (b : Boxes s) (u : p.profiles s b) (i : 2 ≤ k)
    (w : slack k ≤ tolerance (2*k)) (z : (B.H:ℝ)^3 ≤ k) :
    Signal.Thermal B k (2*k) ∧ Constructed k ∧ Observations B l k s := by
  have a := p.panel.thermal i z w
  exact ⟨a,a.volume (by omega),p.all b u i⟩

#print axioms Family.panel
#print axioms Family.stops
#print axioms Family.all
#print axioms Family.together

end YMCS.Level
