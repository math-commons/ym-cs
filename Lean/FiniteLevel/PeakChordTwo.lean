import PeakChordProduct
/-!
# A two-link path follows its chord to second order on each subinterval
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

def chordPath (g₀ g₁ f₀ f₁ : SU) (t : ℝ) := chordLink g₀ g₁ t * chordLink f₀ f₁ t

theorem chordPath_linear (p : Ends r g₀ g₁) (q₀ : Ends r f₀ f₁)
    (sm : r ≤ 1/4) (z : Interval s t) :
    ‖(chordPath g₀ g₁ f₀ f₁ t).val - (chordPath g₀ g₁ f₀ f₁ s).val -
      (t-s) • ((g₁*f₁).val-(g₀*f₀).val)‖ ≤ 188*(t-s)*r^2 := by
  have u₀ : Interval 0 t := ⟨le_rfl,z.pos,z.right⟩
  let E := productRest (chordLink g₀ g₁ s) (chordLink g₀ g₁ t)
    (chordLink f₀ f₁ s) (chordLink f₀ f₁ t)
  have a : ‖E‖ ≤ 2*(9*r)*(8*(t-s)*r) :=
    productRest_bound (p.position sm z.prefix) (q₀.position sm u₀) (p.speed sm z) (q₀.speed sm z)
  have b₀ : ‖(t-s) • productRest g₀ g₁ f₀ f₁‖ ≤ (t-s)*(4*r^2) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg z.diff]
    exact mul_le_mul_of_nonneg_left (productRest_small p q₀) z.diff
  let err (g f : SU) := (chordLink g f t).val - (chordLink g f s).val - (t-s) • (f.val-g.val)
  rw [show (chordPath g₀ g₁ f₀ f₁ t).val - (chordPath g₀ g₁ f₀ f₁ s).val -
      (t-s) • ((g₁*f₁).val-(g₀*f₀).val) =
      (E - (t-s) • productRest g₀ g₁ f₀ f₁) + (err g₀ g₁ + err f₀ f₁) by
    unfold E err productRest chordPath
    module]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add a b₀))
    ((norm_add_le _ _).trans (add_le_add (p.linear sm z) (q₀.linear sm z)))).trans_eq (by ring))

#print axioms chordPath_linear

end YMCS.Peak.Lattice
