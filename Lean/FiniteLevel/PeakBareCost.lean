import PeakBareSine
/-!
# Quadratic error for the scalar part of a small plaquette
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

lemma moved_defect (hr : 0 < r) (sm : r ≤ 1) (hd : 0 ≤ d) (low : d ≤ 2*r^4)
    (p : op.d g 1 ≤ r^2) (a : op.d f g ≤ 4*d) :
    (defect f)^2 - (defect g)^2 ≤ 820*d*r^4 := by
  have b := op.triangle f g 1
  have y : op.d f 1 ≤ 9*r^2 := by
    linarith only [a,b,p,low,pow_le_pow_of_le_one hr.le sm (show 2 ≤ 4 by decide)]
  have e := defect_distance f
  have z := defect_distance g
  have hp : 0 ≤ op.d g 1 := norm_nonneg _
  have hy : 0 ≤ op.d f 1 := norm_nonneg _
  have t : defect f + defect g ≤ 41*r^4 := by
    linarith only [e,z,pow_le_pow_left₀ hy y 2,pow_le_pow_left₀ hp p 2]
  have l : defect f - defect g ≤ 20*d := by
    have m := mul_le_mul (show op.d f 1 - op.d g 1 ≤ 4*d by linarith only [a,b])
        (show op.d f 1 + op.d g 1 ≤ 10 by linarith only [p,y,pow_le_one₀ hr.le sm (n:=2)])
        (add_nonneg hy hp) (by positivity)
    linarith only [m,e,z]
  have u₀ : 0 ≤ defect f + defect g := by linarith only [e,z,sq_nonneg (op.d g 1),sq_nonneg (op.d f 1)]
  linarith only [mul_le_mul l t u₀ (by positivity)]

#print axioms moved_defect

end YMCS.Peak.Lattice
