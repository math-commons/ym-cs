import AbsoluteSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Continuous multiplicative evaluation of an absolutely summable family
of occurrence coefficients, including the Gaussian integrals.
-/

namespace YMCS.Evaluation

open AbsoluteSeries UniformSpace AddMonoidAlgebra MeasureTheory NormedSpace Finset
open scoped Ring

noncomputable section
variable {M : Type*} [AddCommMonoid M]

structure Value (M : Type*) [AddCommMonoid M] where
  atM : M → ℂ
  le : ∀ i, ‖atM i‖ ≤ 1
  zero : atM 0 = 1
  prod : ∀ i j, atM (i+j) = atM i * atM j

variable (v : Value M)

def value (x : A M) := ∑' i, v.atM i * entry i x

theorem bounded (i : M) (x : A M) :
    ‖v.atM i * entry i x‖ ≤ ‖entry i x‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (v.le _)

theorem converges (x : A M) : Summable (fun i => v.atM i * entry i x) :=
  (absolute x).1.of_norm_bounded fun i => bounded v i x

theorem contract (x : A M) : ‖value v x‖ ≤ ‖x‖ :=
  (tsum_of_norm_bounded (absolute x).1.hasSum (fun i => bounded v i x)).trans (absolute x).2

def test : A M →L[ℝ] ℂ := LinearMap.mkContinuous
  ({ toFun := value v
     map_add' := by
       intro x y
       simp only [value,AbsoluteSeries.add,mul_add]
       exact (converges v x).tsum_add (converges v y)
     map_smul' := by
       intro c x
       simp only [value,scale,mul_smul_comm,RingHom.id_apply]
       exact ((converges v x).hasSum.const_smul c).tsum_eq } : A M →ₗ[ℝ] ℂ)
  1 (fun x => by simpa using contract v x)

theorem basis_eval (m : M) (z : ℂ) : test v (atom m z) = v.atM m * z := by
  classical
  change value v _ = _
  rw [value,tsum_eq_single m]
  · simp [atom]
  · intro i hi
    simp [atom,Ne.symm hi]

theorem unit_eval : test v 1 = 1 := by
  have e : (1 : A M) = atom 0 1 := by rw [atom,← one_def,Completion.coe_one]
  rw [e,basis_eval,v.zero,mul_one]

theorem mul_atom (m : M) (z : ℂ) (y : A M) :
    test v (atom m z * y) = test v (atom m z) * test v y := by
  have h := ((reconstruct y).mul_left (atom m z)).map (test v) (test v).continuous
  have g := ((reconstruct y).map (test v) (test v).continuous).mul_left (test v (atom m z))
  apply h.unique
  refine g.congr_fun fun i => ?_
  simp only [Function.comp_def,atom_mul,basis_eval,v.prod]
  ring

theorem multiply (x y : A M) : test v (x*y) = test v x * test v y := by
  have h := ((reconstruct x).mul_right y).map (test v) (test v).continuous
  have g := ((reconstruct x).map (test v) (test v).continuous).mul_right (test v y)
  exact h.unique (g.congr_fun fun i => mul_atom v i (entry i x) y)

def evaluate : A M →ₐ[ℝ] ℂ :=
  AlgHom.ofLinearMap (test v).toLinearMap (unit_eval v) (multiply v)

theorem inverse {x : A M} (h : IsUnit x) :
    test v (x⁻¹ʳ) = (test v x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← multiply,Ring.inverse_mul_cancel _ h,unit_eval]

theorem exponential (x : A M) : test v (exp x) = Complex.exp (test v x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (evaluate v) (test v).continuous x

theorem integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Ω → A M) (h : IsUnit (∫ x, exp (X x) ∂μ)) :
    test v (∫ x, exp (X x) ∂μ) = ∫ x, Complex.exp (test v (X x)) ∂μ := by
  have hv : test v (∫ x, exp (X x) ∂μ) ≠ 0 :=
    (h.map (evaluate v)).ne_zero
  have hi : Integrable (fun x => exp (X x)) μ := by
    by_contra bad
    exact hv (by rw [integral_undef bad,map_zero])
  rw [← (test v).integral_comp_comm hi]
  simp_rw [exponential]

theorem series {x : A M}
    (s : Summable (fun n : ℕ => ‖x^(n+1)‖ / (n+1:ℝ))) :
    test v (ArrayLog.series x) = ArrayLog.series (test v x) := by
  have h : Summable (fun n : ℕ => ((-1:ℝ)^n/(n+1:ℝ)) • x^(n+1)) := by
    refine s.of_norm_bounded fun n => ?_
    rw [norm_smul,norm_div,norm_pow,norm_neg,norm_one,one_pow,
      Real.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
    exact le_of_eq (by ring)
  rw [ArrayLog.series,ArrayLog.series,(test v).map_tsum h]
  refine tsum_congr fun n => ?_
  rw [map_smul]
  exact congrArg (fun z => ((-1:ℝ)^n/(n+1:ℝ)) • z) (map_pow (evaluate v) _ _)

end
end YMCS.Evaluation
