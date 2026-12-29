import LoopStepScalar
/-!
# Shared-link cost of two independent paths is the squared occupancy sum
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

namespace Step
open Reference Vacuum.Forest

namespace Fan

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq L]

def occupancy (w : P → ℝ) (links : P → Finset L) (e : L) :=
  ∑ p, if e ∈ links p then w p else 0

lemma overlap (w : P → ℝ) (links : P → Finset L) :
    ∑ p, ∑ q, w p * w q * ((links p ∩ links q).card:ℝ) =
      ∑ e, occupancy w links e ^ 2 := by
  simp only [occupancy,pow_two,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm (s:=Finset.univ (α:=L))]
  apply Finset.sum_congr rfl
  intro q _
  calc
    _ = ∑ _e ∈ links p ∩ links q, w p * w q := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [← show Finset.univ.filter (fun e => e ∈ links p ∩ links q) =
        links p ∩ links q by ext; simp, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases a : e ∈ links p <;> by_cases b : e ∈ links q <;> simp [a,b,mul_comm]

end Fan

end Step

#print axioms Step.Fan.overlap

end YMCS.Torus.WilsonLoop.Time
