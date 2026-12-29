import WilsonPhysical
/-!
# Uniform raw Wilson estimates on refinements of a fixed even terminal shape
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}


def Exposure (l : ℕ+) (M : Shape) (h : ℕ) (β : ℝ) (k : ℕ) (t θ : ℝ) :=
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 0 < a → sideRatio l h n a ≤ t →
      LagBound (levelβ l β n) k (0:Site (lattice l M n)) a 0 1 2 θ

structure Setup (l : ℕ+) (M : Shape) (h : ℕ) (β : ℝ) (k : ℕ) (t θ : ℝ) : Prop where
  scale : 2 ≤ l.val
  even : EvenBox M
  live : 0 < h
  large : 1 ≤ β
  power : 0 < θ
  small : θ < 1
  threshold : 0 < t
  exposed : Exposure l M h β k t θ

theorem Setup.fixed (u : Setup l M h β k t θ) (y : s ∈ Set.Ioc (0:ℝ) t) :
    OpenData (lattice l M) (levelβ l β) k (squareAt l M h s) θ atTop := by
  have v := positive_side u.scale u.live y.1
  have e (n : ℕ) := even_finer u.even n l
  have f (n : ℕ) := levelβ_ge u.large n l
  refine ⟨⟨span_grows u.scale M,?_⟩,?_⟩
  · filter_upwards [u.exposed,v] with i p z
    exact cool_of_lag (e i) (f i) u.power (p _ z ((ratio_le _ y.1 u.live _).trans y.2))
  filter_upwards [u.exposed,v] with i p z
  exact ⟨e i,f i,(p _ z ((ratio_le _ y.1 u.live _).trans y.2)).1⟩

theorem setup_of_raw (d : 2 ≤ l.val) (e : EvenBox M) (g : 0 < h) (m : roomier M (2*h))
    (b : 1 ≤ β) (a : 0 < θ) (c : θ < 1) (p : 0 < t) (q : t ≤ 1)
    (r : ∀ n : ℕ, 0 < n → j ≤ n → ∀ a : ℕ, 0 < a → sideRatio l h n a ≤ t →
      Raw (lattice l M n) (β * l.val ^ n) k a θ) :
    Setup l M h β k t θ := by
  refine ⟨d,e,g,b,a,c,p,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop j] with n s hi
  intro a u v
  have y := side_fits m (v.trans q) g
  exact r n s hi a u v 0 0 1 (by decide) (y 0) (y 1) 2 (by decide) (by decide)

#print axioms Exposure
#print axioms Setup
#print axioms Setup.fixed
#print axioms setup_of_raw
end YMCS.Torus.WilsonLoop.Profile
