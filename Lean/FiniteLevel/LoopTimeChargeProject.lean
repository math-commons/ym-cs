import LoopTimeChargeRated
/-!
# Subtracting the normalized identity matrix from a coefficient feature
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
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

def traceless (a : I × I → ℂ) (z : ℂ) (i : I × I) := a i - if i.1 = i.2 then z else 0

lemma project (a b : I × I → ℂ) (z w : ℂ)
    (h : ∑ i, a (i,i) = z) (k : ∑ i, b (i,i) = w) (d : ℕ) (p : Fintype.card I = d)
    (v : 0 < d) :
    (∑ i, conj (traceless a (z/d) i) * traceless b (w/d) i) =
      (∑ i, conj (a i) * b i) - conj z * w / d := by
  have t : (d:ℂ) ≠ 0 := by exact_mod_cast v.ne'
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [traceless,map_sub,sub_mul,mul_sub,apply_ite (starRingEnd ℂ),map_zero,
    mul_ite,ite_mul,mul_zero,zero_mul,sum_sub_distrib]
  simp [sum_sub_distrib,p]
  rw [← sum_mul,← map_sum,h,← mul_sum,k]
  field_simp
  ring

end Charge

#print axioms Charge.project

end YMCS.Torus.WilsonLoop.Time
