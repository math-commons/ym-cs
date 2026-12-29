import ResolvedConnected
/-!
# Exact finite combinations of connected Wilson moment rows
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


def row (f : Field N → ℝ) (d : Field N → ℂ) (t i n : ℕ) :=
  moment f d (i+1+(t+n)) - moment f d (i+1) * moment f d (t+n)

def combo (f : Field N → ℝ) (d : Field N → ℂ) (s : Finset ℕ) (c : ℕ → ℂ) :=
  ∑ i ∈ s, C (c i) * centered f d (X^(i+1))

theorem combo_coeff (f : Field N → ℝ) (d : Field N → ℂ) (s : Finset ℕ) (c : ℕ → ℂ)
    {j : ℕ} (v : j ∈ s) : (combo f d s c).coeff (j+1) = c j := by
  rw [combo,finsetSum_coeff]
  simp [centered,mul_sub,coeff_sub,← map_mul,v]

theorem rows (h : Continuous f) (a : Normalized d) (s : Finset ℕ) (c : ℕ → ℂ) (t n : ℕ) :
    read f d (combo f d s c * X^(t+n)) =
      (∑ i ∈ s, c i • row f d t i) n := by
  induction s using Finset.induction_on with
  | empty => simp [combo,read,value]
  | @insert i s hi ih =>
    rw [show combo f d (insert i s) c =
      C (c i) * centered f d (X^(i+1)) + combo f d s c from sum_insert hi,
      add_mul,add h a.integrable,ih,mul_assoc,const,covariance h a,sum_insert hi]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,row,moment,pow_add]

#print axioms combo_coeff
#print axioms rows

end YMCS.Resolved
