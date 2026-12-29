import LoopTimeInsertion
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
/-!
# Rational powers of the positive one-step operator
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

lemma positive (t : ℝ≥0) : 0 ≤ A.T t := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff]
  refine ⟨fun _ _ => A.symm _ _ _,fun x => ?_⟩
  rw [← add_halves t,A.law,A.symm,inner_self_eq_norm_sq_to_K]
  change (0:ℂ) ≤ (↑‖A.T (t/2) x‖ : ℂ)^2
  rw [← Complex.ofReal_pow]
  exact Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩

lemma short (t : ℝ≥0) : ‖A.T t‖ ≤ 1 :=
  (A.T t).opNorm_le_bound zero_le_one fun x => (A.contract _ x).trans_eq (one_mul _).symm

lemma zero : A.T 0 = 1 :=
  ContinuousLinearMap.ext A.start

lemma powers (t : ℝ≥0) (n : ℕ) : A.T t ^ n = A.T ((n:ℝ≥0) * t) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul,zero]
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ContinuousLinearMap.ext fun x => (A.law _ _ x).symm

variable [CompleteSpace E]

lemma roots (t : ℝ≥0) {n : ℕ} (b : n ≠ 0) :
    (A.T t ^ n) ^ (n:ℝ)⁻¹ = A.T t := by
  have w := positive A t
  rw [← CFC.rpow_natCast _ _ w,
    CFC.rpow_rpow_of_exponent_nonneg _ _ _ (by positivity) (by positivity) w,
    mul_inv_cancel₀ (by exact_mod_cast b),CFC.rpow_one _ w]

theorem fraction (m : ℕ) {n : ℕ} (b : n ≠ 0) :
    A.T ((m:ℝ≥0)/n) = A.T 1 ^ ((m:ℝ)/n) := by
  have z := roots A ((m:ℝ≥0)/n) b
  rw [powers,mul_div_cancel₀ _ (by exact_mod_cast b : (n:ℝ≥0) ≠ 0)] at z
  have w := positive A 1
  rw [div_eq_mul_inv (m:ℝ),
    ← CFC.rpow_rpow_of_exponent_nonneg _ _ _ (by positivity) (by positivity) w,
    CFC.rpow_natCast _ _ w,powers,mul_one,z]

omit [CompleteSpace E] in
lemma orbit_continuous (x : E) {t : ℝ≥0} (h : 0 < t) :
    ContinuousAt (fun s => A.T s x) t := by
  have p := InfiniteBox.orbit_cont A x (s:=t/2) (by positivity)
  have q : Continuous (fun s : ℝ≥0 => s - t/2) := by fun_prop
  refine (p.comp q).continuousAt.congr ?_
  filter_upwards [lt_mem_nhds (half_lt_self h)] with s k
  change A.T (s-t/2) (A.T (t/2) x) = A.T s x
  rw [← A.law,tsub_add_cancel_of_le k.le]

end Transfer

#print axioms Transfer.positive
#print axioms Transfer.short
#print axioms Transfer.zero
#print axioms Transfer.powers
#print axioms Transfer.roots
#print axioms Transfer.fraction
#print axioms Transfer.orbit_continuous

end YMCS.Torus.WilsonLoop.Time
