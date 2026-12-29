import LoopTimeChargeEdge
/-!
# The real part changes only on incident faces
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (x : Base N) (e : Plane.Edge N)

lemma deformed_zero (w : src e ≠ dst e) (h v : Line N) (A B : Links N) :
    deformed x e 0 h v A B = half (ordinary e v A B) := by
  simpa [pin_zero,angle] using (bent x e w h v A B 0).symm

lemma deformed_re (w : src e ≠ dst e) (h v : Line N) (A B : Links N) (t : ℝ) :
    (deformed x e t h v A B).re =
    (if src e = x ∨ dst e = x then Real.cosh t else 1) * half (ordinary e v A B) := by
  have u := deformed_zero x e w h v A B
  rw [← Complex.ofReal_re (half (ordinary e v A B)),← u]
  unfold deformed
  by_cases a : src e = x
  · simp [a,shifted_real,shifted_zero]
  by_cases d : dst e = x
  · simp only [a,d,if_false,if_true,or_true,← Complex.ofReal_neg,shifted_real,Real.cosh_neg,
      neg_zero,shifted_zero,Complex.ofReal_re]
  simp [a,d]

lemma deformed_bound (z : ℂ) (h v : Line N) (A B : Links N) :
    ‖deformed x e z h v A B‖ ≤ Real.cosh z.re := by
  unfold deformed
  split
  · exact shifted_bound _ _
  split
  · simpa using shifted_bound (-z) (back (h x) (v (src e)) (v (dst e)) (A e) (B e))
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (half_bound _).trans (Real.one_le_cosh _)

end Charge

#print axioms Charge.deformed_zero
#print axioms Charge.deformed_re
#print axioms Charge.deformed_bound

end YMCS.Torus.WilsonLoop.Time
