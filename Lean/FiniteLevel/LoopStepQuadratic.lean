import LoopStepGeo
/-!
# Absorbing smoothing and fan errors with a quadratic logarithmic barrier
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
open Real

lemma root_scale {x w : ℝ} (p : 1 ≤ x) (q : x ≤ w) (t : w ≤ 2*x) :
    √(w^2+(x-1)) ≤ 3*x := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  have b : 0 ≤ w := by linarith
  nlinarith

lemma lift {x y w a c B : ℝ} (p : 1 ≤ x) (h : 0 ≤ y) (q : x ≤ w) (t : w ≤ 2*x)
    (r : 1 ≤ B) (k : 0 ≤ c) (m : y+8*c ≤ x)
    (s : a ≤ B*y^2) (e : ℝ) (d : e ≤ 4 * (B*y^2)/w) :
    (1+c/w^2)*a+c*e+c*√(w^2+(x-1)) ≤ B*x^2 := by
  have z : 0 ≤ B := by linarith
  have o : 0 < w := by linarith
  have i : y ≤ x := by linarith
  have u : B*y^2/w ≤ B*x := by
    apply (div_le_iff₀ o).mpr
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ z
    nlinarith
  have v : B*y^2/w^2 ≤ B*x := by
    refine le_trans (b:=B*y^2/w) ?_ u
    apply div_le_div_of_nonneg_left (by positivity) o
    nlinarith
  have a₀ := mul_le_mul_of_nonneg_left s (show 0 ≤ 1+c/w^2 by positivity)
  have a₁ := mul_le_mul_of_nonneg_left (show e ≤ 4*(B*x) by
    rw [mul_div_assoc] at d
    linarith only [u,d]) k
  have a₂ := mul_le_mul_of_nonneg_left (show √(w^2+(x-1)) ≤ 3*(B*x) by
    nlinarith only [root_scale p q t, mul_le_mul_of_nonneg_right r (show 0 ≤ x by linarith)]) k
  have a₃ := mul_le_mul_of_nonneg_left v k
  have a₄ := mul_le_mul_of_nonneg_left
    (show y^2+8*c*x ≤ x^2 by nlinarith) z
  simp only [div_eq_mul_inv] at a₀ a₃ ⊢
  linarith only [a₀,a₁,a₂,a₃,a₄]

end Fan

end Step

#print axioms Step.Fan.root_scale
#print axioms Step.Fan.lift

end YMCS.Torus.WilsonLoop.Time
