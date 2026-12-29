import MirrorNorm
/-!
# Finite sums, products and powers of link observables with unequal costs
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

variable {I : Type} {c : I → ℝ} {A : I → Field N → ℂ}

lemma Size.sum (h : ∀ i, Size (A i) (c i)) (s : Finset I) :
    Size (fun U => ∑ i ∈ s, A i U) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Size.zero N
  | @insert i s t ih =>
    simp only [sum_insert t]
    exact (h i).add ih

lemma Size.prod (h : ∀ i, Size (A i) (c i)) (s : Finset I) :
    Size (fun U => ∏ i ∈ s, A i U) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Size.one N
  | @insert i s t ih =>
    simp only [prod_insert t]
    exact (h i).mul ih

lemma Size.power (h : Size P x) (k : ℕ) : Size (fun U => P U ^ k) (x^k) := by
  induction k with
  | zero => simpa using Size.one N
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

lemma Size.const_mul (h : Size P x) {z : ℂ} (e : ‖z‖ ≤ 1) :
    Size (fun U => z * P U) x :=
  ((Size.scalar _ z).mul h).le (mul_le_of_le_one_left h.nn e)

#print axioms Size.sum
#print axioms Size.prod
#print axioms Size.power
#print axioms Size.const_mul

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
