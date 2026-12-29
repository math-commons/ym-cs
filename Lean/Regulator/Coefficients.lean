import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
/-!
A finite, weighted algebra of independent occurrence labels for Chapter 3.
Convolution only needs an additive commutative monoid. A counter for
each label can saturate at its overflow value.
-/

open Finset AddMonoidAlgebra
namespace YMCS.Coefficients

noncomputable section

class Weight (M : Type*) [AddCommMonoid M] where
  w : M → ℝ
  pos : ∀ m, 0 < w m
  unit : w 0 = 1
  sub : ∀ i j, w (i+j) ≤ w i * w j

open Weight
variable {M : Type*} [AddCommMonoid M] [Fintype M] [Weight M]

def coordinates (M : Type*) [AddCommMonoid M] [Fintype M] [Weight M] :
    AddMonoidAlgebra ℂ M →ₗ[ℝ] PiLp 1 (fun _ : M => ℂ) where
  toFun x := WithLp.toLp 1 (fun i => w i • x.coeff i)
  map_add' x y := by ext i; simp [smul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

theorem faithful : Function.Injective (coordinates M) := by
  intro a b hab
  ext i
  have eq : w i • a.coeff i = w i • b.coeff i :=
    congrArg (fun x : PiLp 1 (fun _ : M => ℂ) => x i) hab
  exact (smul_right_injective ℂ (pos i).ne') eq

scoped instance additive : NormedAddCommGroup (AddMonoidAlgebra ℂ M) :=
  NormedAddCommGroup.induced _ _ (coordinates M) faithful

theorem size (x : AddMonoidAlgebra ℂ M) :
    ‖x‖ = ∑ i, w i * ‖x.coeff i‖ := by
  change ‖coordinates M x‖ = _
  rw [PiLp.norm_eq_of_L1]
  refine sum_congr rfl fun i _ => ?_
  change ‖w i • x.coeff i‖ = _
  rw [norm_smul, Real.norm_of_nonneg (pos i).le]

theorem monomial (m : M) (c : ℂ) : ‖single m c‖ = w m * ‖c‖ := by
  classical
  rw [size, Fintype.sum_eq_single m]
  · simp
  · intro i hi
    simp [Ne.symm hi]

theorem bound (x y : AddMonoidAlgebra ℂ M) :
    ‖x*y‖ ≤ ‖x‖ * ‖y‖ := by
  have spread (a : AddMonoidAlgebra ℂ M) : ∑ i, single i (a.coeff i) = a := by
    rw [← Finsupp.sum_fintype a.coeff single (fun i => by simp)]
    exact sum_coeff_single a
  calc
    _ = ‖(∑ i, single i (x.coeff i)) * ∑ j, single j (y.coeff j)‖ := by
      rw [spread x, spread y]
    _ ≤ _ := by
      rw [sum_mul, size x, size y, sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [mul_sum, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [single_mul_single, monomial, norm_mul, mul_mul_mul_comm (w i)]
      exact mul_le_mul_of_nonneg_right (sub i j) (by positivity)

scoped instance ring : NormedCommRing (AddMonoidAlgebra ℂ M) where
  dist_eq a b := dist_eq_norm_neg_add a b
  norm_mul_le := bound

scoped instance algebra : NormedAlgebra ℝ (AddMonoidAlgebra ℂ M) where
  norm_smul_le c a := by
    change ‖coordinates M (c • a)‖ ≤ ‖c‖ * ‖coordinates M a‖
    rw [map_smul, norm_smul]

scoped instance ratAlgebra : NormedAlgebra ℚ (AddMonoidAlgebra ℂ M) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

scoped instance normalized : NormOneClass (AddMonoidAlgebra ℂ M) where
  norm_one := by rw [one_def, monomial, unit, norm_one, one_mul]

scoped instance finite : FiniteDimensional ℝ (AddMonoidAlgebra ℂ M) :=
  (LinearEquiv.trans (coeffLinearEquiv ℝ) (Finsupp.linearEquivFunOnFinite ℝ ℂ M)).symm.finiteDimensional

scoped instance complete : CompleteSpace (AddMonoidAlgebra ℂ M) :=
  FiniteDimensional.complete ℝ _

scoped instance countable : SecondCountableTopology (AddMonoidAlgebra ℂ M) := by
  let e : AddMonoidAlgebra ℂ M ≃ₗ[ℝ] (M → ℂ) :=
    LinearEquiv.trans (coeffLinearEquiv ℝ) (Finsupp.linearEquivFunOnFinite ℝ ℂ M)
  exact e.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology

theorem extract (s : Finset M) (x : AddMonoidAlgebra ℂ M) :
    ∑ m ∈ s, w m * ‖x.coeff m‖ ≤ ‖x‖ := by
  rw [size]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => mul_nonneg (pos i).le (norm_nonneg _))

end
end YMCS.Coefficients
