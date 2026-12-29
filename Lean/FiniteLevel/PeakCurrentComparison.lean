import PeakCurrentBox
/-!
# Localized value comparison from the current estimate alone
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}

def localCost (K J m L : ℝ) := currentCost K J*m^5*volumeCost L

theorem CurrentEstimate.compares (law : CurrentEstimate paths A₀ R J)
    (p₀ : Chart U (m*h)) (o : Site M) (hh : 0 < h) (hs : h ≤ 1)
    (hl : 0 ≤ L) (hm : 0 < m) (sm : m*h ≤ 1/4) (use₀ : 20*(m*h) ≤ R)
    (hb : b ≤ m) (hc : c ≤ m^2)
    (hk : 0 ≤ K) (hj : 0 ≤ J) (p : Matched P paths K) (f : SymmetricForm P h) :
    Compares P o h L b c (localCost K J m L) U A₀ := by
  intro W edit
  have z := law.integrate (edit.covers hh) p₀ (edit.chart hh hb hc)
    (by positivity) sm hh use₀ hk p f
  have cost := currentCost_nonneg hk hj
  let T := zone (radius h o) (L+h)
  have vol : h^3*T.card ≤ volumeCost L := by
    refine (zone_card o hh (show h ≤ L+h by linarith)).trans ?_
    unfold volumeCost
    gcongr
  refine z.trans (add_le_add le_rfl ?_)
  unfold localCost
  linarith only [mul_le_mul_of_nonneg_left vol
    (show 0 ≤ currentCost K J*m^5*h^2 by positivity)]

#print axioms CurrentEstimate.compares

end YMCS.Peak.Lattice
