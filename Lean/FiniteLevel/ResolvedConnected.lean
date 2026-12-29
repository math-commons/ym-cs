import ResolvedFaithful
/-!
# Every nonconstant Wilson polynomial has connected partners at arbitrarily large orders
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}


def moment (f : Field N → ℝ) (d : Field N → ℂ) (k : ℕ) := read f d (X^k)

def centered (f : Field N → ℝ) (d : Field N → ℂ) (P : ℂ[X]) := P - C (read f d P)

theorem covariance (h : Continuous f) (a : Normalized d) (P : ℂ[X]) (n : ℕ) :
    read f d (centered f d P * X^n) =
      read f d (P*X^n) - read f d P * moment f d n := by
  have z := add h a.integrable (centered f d P * X^n) (C (read f d P) * X^n)
  rw [← add_mul,centered,sub_add_cancel,const] at z
  exact eq_sub_of_add_eq z.symm

theorem Tests.often (v : Tests f d) (p : P ≠ 0) :
    ∃ᶠ n : ℕ in atTop, read f d (P * X^n) ≠ 0 := by
  rw [frequently_atTop]
  intro m
  obtain ⟨n,w⟩ := v _ (mul_ne_zero p (pow_ne_zero m X_ne_zero))
  exact ⟨m+n,Nat.le_add_right _ _,by rwa [pow_add,← mul_assoc]⟩

theorem Tests.connect (v : Tests f d) (h : Continuous f) (a : Normalized d)
    (p : ∀ z : ℂ, P ≠ C z) :
    ∃ᶠ n : ℕ in atTop, read f d (P*X^n) ≠ read f d P * moment f d n := by
  have e : centered f d P ≠ 0 := sub_ne_zero.mpr (p _)
  exact (v.often e).mono fun n x => by rwa [covariance h a,sub_ne_zero] at x

theorem Tests.single (v : Tests f d) (h : Continuous f) (a : Normalized d) :
    ∃ᶠ n : ℕ in atTop, moment f d (n+1) ≠ moment f d 1 * moment f d n := by
  simpa only [moment,pow_succ',pow_zero,mul_one] using v.connect h a X_ne_C

#print axioms covariance
#print axioms Tests.often
#print axioms Tests.connect
#print axioms Tests.single

end YMCS.Resolved
