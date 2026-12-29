import LoopTimeChargeFundamental
/-!
# Character probes generate every polynomial observation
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

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable (B : E →L[ℂ] F) (i : ℕ) {D : Submodule ℂ F}

lemma mul_X_cheb (P : Polynomial ℂ) (m : ℕ) :
    (2:ℂ) • (P * X * Chebyshev.U ℂ m) =
    P * Chebyshev.U ℂ ((m:ℤ)+1) + P * Chebyshev.U ℂ ((m:ℤ)-1) := by
  rw [Chebyshev.U_add_one,two_smul]
  ring

lemma cheb_powers (r : ∀ m, B (modeVector A i m) ∈ D) (n m : ℕ) :
    B (vector A i (X^n * Chebyshev.U ℂ m)) ∈ D := by
  induction n generalizing m with
  | zero => rw [pow_zero,one_mul]; exact r m
  | succ n ih =>
    rw [pow_succ]
    apply (D.smul_mem_iff (show (2:ℂ) ≠ 0 by norm_num)).mp
    rw [← map_smul,← vector_scale,← smul_eq_C_mul,mul_X_cheb,vector_add,map_add]
    apply D.add_mem
    · simpa only [Nat.cast_succ] using ih (m+1)
    cases m with
    | zero => simp [vector,operator]
    | succ m => simpa only [Nat.cast_succ,add_sub_cancel_right] using ih m

lemma cheb_span (r : ∀ m, B (modeVector A i m) ∈ D) (P : Polynomial ℂ) :
    B (vector A i P) ∈ D := by
  induction P using Polynomial.induction_on' with
  | add P Q u v => rw [vector_add,map_add]; exact D.add_mem u v
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,vector_scale,map_smul]
    apply D.smul_mem
    simpa using cheb_powers A B i r n 0

end Charge

#print axioms Charge.mul_X_cheb
#print axioms Charge.cheb_powers
#print axioms Charge.cheb_span

end YMCS.Torus.WilsonLoop.Time
