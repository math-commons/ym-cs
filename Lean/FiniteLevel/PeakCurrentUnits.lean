import PeakCurrentAnswer
/-!
# Positivity and symmetry for any choice of mesh weight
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

lemma pair_uniform (hh : 0 < h) (v w : Uniform M) :
    pair h v w = h^3 * pair 1 v w := by
  rw [pair_sum hh,pair_sum zero_lt_one,one_pow,one_mul]

theorem PositiveExact.units (p : PositiveExact P 1 c) (hh : 0 < h) : PositiveExact P h c := by
  intro F e
  have y := p F e
  simp only [← pair_norm_sq] at y ⊢
  simp only [pair_uniform hh,← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left y (by positivity)

theorem SymmetricForm.units (f : SymmetricForm P 1) (hh : 0 < h) : SymmetricForm P h := by
  intro D E
  simp only [form,pairing_scale hh]
  exact congrArg _ (f D E)

structure CurrentData (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M))
    (paths : Axis → List (Tap Axis)) (A₀ : Field M → ℝ) (K c R J : ℝ) : Prop where
  symmetric : SymmetricForm P 1
  matched : Matched P paths K
  positive : PositiveExact P 1 c
  first : CurrentEstimate paths A₀ R J

#print axioms PositiveExact.units
#print axioms SymmetricForm.units

end YMCS.Peak.Lattice
