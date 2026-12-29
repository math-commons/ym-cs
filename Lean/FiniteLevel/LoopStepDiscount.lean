import LoopStepMesh
/-!
# Stability of the product of two perturbed denominators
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

variable {A δ : ℝ} {X Y P Q : ℂ}
lemma side_discount (a : 0 < A) (d : δ ≤ A/2) (h : ‖X - (A:ℂ)‖ ≤ δ) :
    A/2 ≤ ‖X‖ ∧ ‖X‖ ≤ 3*A/2 := by
  have m := norm_sub_norm_le X (A:ℂ)
  have r := norm_sub_norm_le (A:ℂ) X
  rw [norm_sub_rev] at r
  rw [Complex.norm_real,Real.norm_of_nonneg a.le] at m r
  constructor <;> linarith

lemma product_discount (a : 0 < A) (d : δ ≤ A/2)
    (h : ‖X - (A:ℂ)‖ ≤ δ) (k : ‖Y - (A:ℂ)‖ ≤ δ) :
    A^2/4 ≤ ‖X * Y‖ ∧ ‖X * Y - (A:ℂ)^2‖ ≤ 5*A*δ/2 := by
  have l := side_discount a d h
  have r := side_discount a d k
  constructor
  · rw [norm_mul]
    nlinarith [mul_le_mul l.1 r.1 (by positivity) (norm_nonneg X)]
  rw [show X * Y - (A:ℂ)^2 = X*(Y-A)+(X-A)*A by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg a.le]
  have y : 0 ≤ δ := (norm_nonneg _).trans h
  linarith only [mul_le_mul l.2 k (norm_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right h a.le]

end Step

#print axioms Step.side_discount
#print axioms Step.product_discount

end YMCS.Torus.WilsonLoop.Time
