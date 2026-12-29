import LoopTimeChargeLinearMap
/-!
# Second-kind characters generate the range of any linear reading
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {F : Type} [AddCommGroup F] [Module ℂ F]

lemma generated_powers (B : Polynomial ℂ →ₗ[ℂ] F) {D : Submodule ℂ F}
    (r : ∀ m : ℕ, B (Chebyshev.U ℂ m) ∈ D) (n m : ℕ) :
    B (X^n * Chebyshev.U ℂ m) ∈ D := by
  induction n generalizing m with
  | zero => rw [pow_zero,one_mul]; exact r m
  | succ n ih =>
    rw [pow_succ]
    apply (D.smul_mem_iff (show (2:ℂ) ≠ 0 by norm_num)).mp
    rw [← map_smul,mul_X_cheb,map_add]
    apply D.add_mem
    · simpa only [Nat.cast_succ] using ih (m+1)
    cases m with
    | zero => simp
    | succ m => simpa only [Nat.cast_succ,add_sub_cancel_right] using ih m

lemma generated (B : Polynomial ℂ →ₗ[ℂ] F) {D : Submodule ℂ F}
    (r : ∀ m : ℕ, B (Chebyshev.U ℂ m) ∈ D) : LinearMap.range B ≤ D := by
  rintro _ ⟨P,rfl⟩
  induction P using Polynomial.induction_on' with
  | add P Q u v => rw [map_add]; exact D.add_mem u v
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul]
    apply D.smul_mem
    simpa using generated_powers B r n 0

end Charge

#print axioms Charge.generated_powers
#print axioms Charge.generated

end YMCS.Torus.WilsonLoop.Time
