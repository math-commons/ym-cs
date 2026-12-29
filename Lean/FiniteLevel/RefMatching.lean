import RefPassage
/-!
# Transferring a common multiplicative scheme to measured reference ratios
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


namespace Data
variable {x y h : ℕ} {W : ℕ → Data} {A : Data}

theorem continuity (a : Tendsto (fun k => (W k).square) atTop (𝓝 A.square))
    (b : Tendsto (fun k => (W k).wide) atTop (𝓝 A.wide))
    (c : Tendsto (fun k => (W k).tall) atTop (𝓝 A.tall))
    (d : Tendsto (fun k => (W k).target) atTop (𝓝 A.target))
    (ha : A.square ≠ 0) (hb : A.wide ≠ 0) (hc : A.tall ≠ 0) :
    Tendsto (fun k => (W k).normalized x y h) atTop (𝓝 (A.normalized x y h)) := by
  exact ((d.mul (a.pow (x+y))).mul ((b.mul c).pow h)).div
    (((a.pow (3*h)).mul (b.pow x)).mul (c.pow y))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) (pow_ne_zero _ hc))

theorem matching (u v z : ℕ → ℂ) (e : ∀ᶠ k in atTop, u k ≠ 0 ∧ v k ≠ 0 ∧ z k ≠ 0)
    (a : Tendsto (fun k => (W k).square * (u k*v k*z k)) atTop (𝓝 A.square))
    (b : Tendsto (fun k => (W k).wide * (u k^2*v k*z k)) atTop (𝓝 A.wide))
    (c : Tendsto (fun k => (W k).tall * (u k*v k^2*z k)) atTop (𝓝 A.tall))
    (d : Tendsto (fun k => (W k).target * (u k^x*v k^y*z k^h)) atTop (𝓝 A.target))
    (ha : A.square ≠ 0) (hb : A.wide ≠ 0) (hc : A.tall ≠ 0) :
    Tendsto (fun k => (W k).normalized x y h) atTop (𝓝 (A.normalized x y h)) := by
  refine (continuity (W:=fun k => (W k).change x y h (u k) (v k) (z k))
    (x:=x) (y:=y) (h:=h) a b c d ha hb hc).congr' ?_
  filter_upwards [e] with k f using invariant _ _ _ _ f.1 f.2.1 f.2.2

end Data

#print axioms Data.continuity
#print axioms Data.matching

end Reference
end YMCS.Torus.WilsonLoop.Time
