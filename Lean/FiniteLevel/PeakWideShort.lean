import PeakSymbolUnit
/-!
# Fixed-radius first variation for short simultaneous changes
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
open Filter
open scoped Topology

def CurrentAt (paths : Axis → List (Tap Axis)) (A₀ : Field M → ℝ) (r J : ℝ) :=
  ∀ U, Chart U r →
    ∀ W T d, 0 ≤ d → d ≤ 2*r^4 → Moved U W d → Agrees T U W →
      A₀ W - A₀ U ≤ work paths U W + J*r^4*d*(T.card:ℝ)

theorem CurrentAt.short_change (law : CurrentAt paths A₀ (20*r) J)
    (z : Short T U W r a) (hr : 0 < r) (sm : r ≤ 1) (hh : 0 < h)
    (hk : 0 ≤ K) (p : Matched P paths K) (f : SymmetricForm P h) :
    (A₀ W-flatAction P h W) - (A₀ U-flatAction P h U) ≤ currentCost K J*r^5*T.card*a := by
  have ap := z.pos
  have low : 8*a*r ≤ 2*(20*r)^4 := by
    linarith only [mul_le_mul_of_nonneg_right z.low hr.le,show 0 ≤ r^4 by positivity]
  have e := law U z.chart W T _ (by positivity) low z.moved z.cover.agrees
  unfold currentCost
  linarith only [e,z.pay hr sm hh hk p f]

#print axioms CurrentAt.short_change

end YMCS.Peak.Lattice
