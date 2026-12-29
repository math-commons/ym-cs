import ResolvedMoments
/-!
# Annihilation of all polynomial correlators contradicts normalization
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


def Normalized (d : Field N → ℂ) := (∫ U, d U ∂prior N) = 1

theorem Normalized.integrable (a : Normalized d) : Integrable d (prior N) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans a)

theorem Normalized.one (a : Normalized d) (f : Field N → ℝ) : read f d 1 = 1 := by
  simpa only [read,value,eval_one,one_mul] using (show (∫ U, d U ∂prior N) = 1 from a)

theorem forced (h : Continuous f) (a : Normalized d)
    (e : ∀ Q : ℂ[X], read f d (P*Q) = 0) (c : ℝ) (n : ℕ) :
    read f d (damp P c ^ n) = 1 := by
  induction n with
  | zero => rw [pow_zero,a.one]
  | succ n ih =>
    have r := add h a.integrable (damp P c ^ (n+1)) (P * (factor P c * damp P c ^ n))
    rw [show damp P c ^ (n+1) + P * (factor P c * damp P c ^ n) = damp P c ^ n by
      unfold damp;ring,ih,e,add_zero] at r
    exact r.symm

theorem faithful (h : Continuous f) (m : Nonatomic f) (a : Normalized d)
    (p : P ≠ 0) : ∃ Q : ℂ[X], read f d (P*Q) ≠ 0 := by
  by_contra! e
  obtain ⟨c,b,w⟩ := exists_ceiling h P
  have u := decay h m a.integrable p b w
  have v : Tendsto (fun n : ℕ => read f d (damp P c ^ n)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr (fun n => (forced h a e c n).symm)
  exact zero_ne_one (tendsto_nhds_unique u v)

def Tests (f : Field N → ℝ) (d : Field N → ℂ) :=
  ∀ P : ℂ[X], P ≠ 0 → ∃ n : ℕ, read f d (P * X^n) ≠ 0

theorem detects (h : Continuous f) (m : Nonatomic f) (a : Normalized d) : Tests f d := by
  intro P p
  by_contra! e
  obtain ⟨Q,u⟩ := faithful h m a p
  apply u
  clear u
  induction Q using Polynomial.induction_on' with
  | add R S b c => rw [mul_add,add h a.integrable,b,c,add_zero]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,const,e,mul_zero]

#print axioms Normalized.integrable
#print axioms Normalized.one
#print axioms forced
#print axioms faithful
#print axioms detects

end YMCS.Resolved
