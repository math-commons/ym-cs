import PeakWideShort
/-!
# Fixed-radius first variation for a normalized interpolation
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

theorem CurrentAt.integrate (law : CurrentAt paths A₀ (20*r) J)
    (z : CoversFaces T U W) (p₁ : Chart U r) (p₂ : Chart W r)
    (hr : 0 < r) (sm : r ≤ 1/4) (hh : 0 < h)
    (hk : 0 ≤ K) (p : Matched P paths K) (f : SymmetricForm P h) :
    A₀ W - A₀ U ≤ flatAction P h W-flatAction P h U + currentCost K J*r^5*T.card := by
  let F (s : ℝ) := A₀ (bridge U W s) - flatAction P h (bridge U W s)
  have e : F 1 - F 0 ≤ currentCost K J*r^5*T.card := by
    exact subdivide F (pow_pos hr 3) (fun _ _ u₀ low =>
      law.short_change (bridge_short z p₁ p₂ hr sm u₀ low) hr (by linarith) hh hk p f)
  unfold F at e
  rw [bridge_one,bridge_zero] at e
  linarith only [e]

#print axioms CurrentAt.integrate

end YMCS.Peak.Lattice
