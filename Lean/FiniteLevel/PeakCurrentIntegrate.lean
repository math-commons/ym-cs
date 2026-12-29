import PeakCurrentEstimate
import PeakCurrentSubdivide
/-!
# The same local first variation controls arbitrary endpoint differences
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

theorem CoversFaces.bridge (z : CoversFaces T U W) (s t : ℝ) :
    CoversFaces T (Lattice.bridge U W s) (Lattice.bridge U W t) := by
  have a (e : Site M × Axis) (p : W e = U e) :
      Lattice.bridge U W t e = Lattice.bridge U W s e :=
    (bridge_fixed U W e p t).trans (bridge_fixed U W e p s).symm
  exact fun x hx i => ⟨a _ (z.agrees x hx i),fun j => a _ ((z x hx i).2 j)⟩

theorem bridge_short (z : CoversFaces T U W) (p₁ : Chart U r) (p₂ : Chart W r)
    (hr : 0 < r) (sm : r ≤ 1/4) (u₀ : Interval s t) (low : t-s ≤ r^3) :
    Short T (bridge U W s) (bridge U W t) r (t-s) := by
  refine ⟨p₁.bridge_chart p₂ hr sm u₀.prefix,z.bridge _ _,
    p₁.bridge_speed p₂ sm u₀,?_,u₀.diff,low⟩
  intro i x
  rw [Pi.sub_apply,Pi.sub_apply,raw_at,raw_at]
  exact (sine_lip _ _).trans (p₁.bridge_change p₂ hr sm u₀ _ _ _)

theorem CurrentEstimate.integrate (law : CurrentEstimate paths A₀ R J)
    (z : CoversFaces T U W) (p₁ : Chart U r) (p₂ : Chart W r)
    (hr : 0 < r) (sm : r ≤ 1/4) (hh : 0 < h)
    (use₀ : 20*r ≤ R) (hk : 0 ≤ K) (p : Matched P paths K) (f : SymmetricForm P h) :
    A₀ W - A₀ U ≤ flatAction P h W-flatAction P h U + currentCost K J*r^5*T.card := by
  let F (s : ℝ) := A₀ (bridge U W s) - flatAction P h (bridge U W s)
  have e : F 1 - F 0 ≤ currentCost K J*r^5*T.card := by
    exact subdivide F (pow_pos hr 3) (fun _ _ u₀ low =>
      law.short_change (bridge_short z p₁ p₂ hr sm u₀ low) hr (by linarith) hh use₀ hk p f)
  unfold F at e
  rw [bridge_one,bridge_zero] at e
  linarith only [e]

#print axioms bridge_short
#print axioms CurrentEstimate.integrate

end YMCS.Peak.Lattice
