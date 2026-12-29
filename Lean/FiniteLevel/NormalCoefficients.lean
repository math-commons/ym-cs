import NormalLocal
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Constructions
/-!
# Recovering the finite monomial expansion of every homogeneous coefficient
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory Metric
variable {ι : Type*} [Fintype ι]
variable {j : ℕ}


def powers (r : Fin j → ι) : ι → ℕ := fun i => (univ.filter (fun a => r a = i)).card

lemma collect (r : Fin j → ι) (x : ι → ℂ) :
    term (powers r) x = ∏ a, x (r a) := by
  rw [← prod_fiberwise univ r (fun a => x (r a))]
  unfold term powers
  apply prod_congr rfl
  intro i _
  rw [← prod_const]
  exact prod_congr rfl fun a ha => congrArg x (mem_filter.mp ha).2.symm

def basis (i : ι) : ι → ℂ := Pi.single i 1

lemma sum_basis (x : ι → ℂ) : (∑ i, x i • basis i) = x := by
  ext t
  simp [basis, Finset.sum_apply, Pi.single_apply]

def poly (p : ContinuousMultilinearMap ℂ (fun _ : Fin j => ι → ℂ) ℂ) : Test ι where
  support := univ.image (powers (ι := ι) (j := j))
  coeff m := ∑ r : Fin j → ι with powers r = m, p (basis ∘ r)

lemma poly_eval (p : ContinuousMultilinearMap ℂ (fun _ : Fin j => ι → ℂ) ℂ)
    (x : ι → ℂ) : (poly p).eval x = p (fun _ => x) := by
  have a := p.toMultilinearMap.map_sum (α := fun _ => ι)
    (fun _ i => x i • basis i)
  simp only [sum_basis] at a
  refine Eq.trans ?_ a.symm
  unfold Test.eval poly
  dsimp
  apply sum_image'
  intro r _
  rw [sum_mul]
  apply sum_congr rfl
  intro v hv
  rw [← (mem_filter.mp hv).2, collect, mul_comm]
  exact (p.toMultilinearMap.map_smul_univ (fun i => x (v i)) (basis ∘ v)).symm

#print axioms collect
#print axioms poly_eval

end YMCS.Normal
