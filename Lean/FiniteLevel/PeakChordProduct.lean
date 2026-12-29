import PeakChordBounds
/-!
# The differential of a two-link path differs from addition by a product of small quantities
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

def productRest (g₀ g₁ f₀ f₁ : SU) :=
  ((g₁*f₁).val - (g₀*f₀).val) - ((g₁.val-g₀.val)+(f₁.val-f₀.val))

lemma productRest_formula (g₀ g₁ f₀ f₁ : SU) :
    productRest g₀ g₁ f₀ f₁ =
      (g₁.val-g₀.val)*(f₁.val-1) + (g₀.val-1)*(f₁.val-f₀.val) := by
  change (g₁.val*f₁.val-g₀.val*f₀.val)-_ = _
  noncomm_ring

theorem productRest_bound (a₀ : op.d g₀ 1 ≤ b) (a₁ : op.d f₁ 1 ≤ b)
    (d₀ : op.d g₁ g₀ ≤ r) (d₁ : op.d f₁ f₀ ≤ r) :
    ‖productRest g₀ g₁ f₀ f₁‖ ≤ 2*b*r := by
  have bp : 0 ≤ b := (norm_nonneg _).trans a₀
  have rp : 0 ≤ r := (norm_nonneg _).trans d₀
  rw [productRest_formula]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul d₀ a₁ (norm_nonneg _) rp))
    ((norm_mul_le _ _).trans (mul_le_mul a₀ d₁ (norm_nonneg _) bp))).trans_eq (by ring))

theorem productRest_small (p : Ends r g₀ g₁) (q₀ : Ends r f₀ f₁) :
    ‖productRest g₀ g₁ f₀ f₁‖ ≤ 4*r^2 :=
  (productRest_bound p.start q₀.last p.close q₀.close).trans_eq (by ring)

#print axioms productRest_formula
#print axioms productRest_bound
#print axioms productRest_small

end YMCS.Peak.Lattice
