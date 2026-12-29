import PeakCurrentPayment
/-!
# One local estimate on first variations of the pure action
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

def CurrentEstimate (paths : Axis → List (Tap Axis)) (A₀ : Field M → ℝ) (R J : ℝ) :=
  ∀ r, 0 < r → r ≤ R → ∀ U, Chart U r →
    ∀ W T d, 0 ≤ d → d ≤ 2*r^4 → Moved U W d → Agrees T U W →
      A₀ W - A₀ U ≤ work paths U W + J*r^4*d*(T.card:ℝ)

def currentCost (K J : ℝ) := workCost K + 8*20^4*J

lemma currentCost_nonneg (hk : 0 ≤ K) (hj : 0 ≤ J) : 0 ≤ currentCost K J := by
  have z := workCost_nonneg hk
  unfold currentCost
  positivity

theorem CurrentEstimate.short_change (law : CurrentEstimate paths A₀ R J)
    (z : Short T U W r a) (hr : 0 < r) (sm : r ≤ 1) (hh : 0 < h)
    (use₀ : 20*r ≤ R) (hk : 0 ≤ K) (p : Matched P paths K) (f : SymmetricForm P h) :
    (A₀ W-flatAction P h W) - (A₀ U-flatAction P h U) ≤ currentCost K J*r^5*T.card*a := by
  have ap := z.pos
  have low : 8*a*r ≤ 2*(20*r)^4 := by
    linarith only [mul_le_mul_of_nonneg_right z.low hr.le,show 0 ≤ r^4 by positivity]
  have e := law _ (by positivity) use₀ U z.chart W T _ (by positivity) low z.moved z.cover.agrees
  unfold currentCost
  linarith only [e,z.pay hr sm hh hk p f]

#print axioms currentCost_nonneg
#print axioms CurrentEstimate.short_change

end YMCS.Peak.Lattice
