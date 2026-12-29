import PeakCurrentIncrement
/-!
# Exact conversion from mesh-weighted to counting sums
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

theorem pairing_scale (hh : 0 < h) (F E : Axis → Uniform M) :
    pairing h F E = h^3 * pairing 1 F E := by
  rw [pairing_sum hh,pairing_sum zero_lt_one,one_pow,one_mul]

theorem SymmetricForm.unscale (f : SymmetricForm P h) (hh : 0 < h) :
    SymmetricForm P 1 := by
  intro F E
  have e := f F E
  unfold form at e ⊢
  rw [pairing_scale hh,pairing_scale hh] at e
  exact mul_left_cancel₀ (by positivity : h^3 ≠ 0) e

lemma dual_eq (U : Field M) (h : ℝ) : dual U h = (h⁻¹)^2 • raw U := by
  funext i x
  simp only [Pi.smul_apply,raw_at,dual]

theorem flat_raw (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (hh : 0 < h)
    (U : Field M) : flatAction P h U = quadratic P 1 (raw U) := by
  rw [flatAction,dual_eq,quadratic,quadratic,form_smul,form_smul_left,
    form,form,pairing_scale hh]
  field_simp

lemma raw_eq (U : Field M) (hh : 0 < h) : raw U = h^2 • dual U h := by
  rw [dual_eq,smul_smul,inv_pow,mul_inv_cancel₀ (by positivity),one_smul]

#print axioms SymmetricForm.unscale
#print axioms flat_raw
#print axioms raw_eq

end YMCS.Peak.Lattice
