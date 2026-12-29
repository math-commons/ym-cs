import LoopTimeChargeRankCurrent
/-!
# Tensor powers realize normalized spin characters by averaging one diagonal entry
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

abbrev Spin (m : ℕ) := Fin m → Color

def liftSpin (m : ℕ) (g : SU) : Mat (Spin m) :=
  Matrix.of fun a b => ∏ i, g.val (a i) (b i)

lemma spin_entry (m : ℕ) (g : SU) : liftSpin m g 0 0 = monomial m g := by
  simp [liftSpin,monomial]

lemma spin_mul (m : ℕ) (g h : SU) : liftSpin m (g*h) = liftSpin m g * liftSpin m h := by
  ext a b
  change (∏ i, ((g.val * h.val) (a i) (b i))) = _
  simp only [Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib,liftSpin,Matrix.of_apply]

lemma spin_inv (m : ℕ) (g : SU) : liftSpin m g⁻¹ = (liftSpin m g)ᴴ := by
  ext a b
  change (∏ i, g.valᴴ (a i) (b i)) = _
  simp only [liftSpin,Matrix.of_apply,conjTranspose_apply,Complex.star_def,map_prod]

lemma spin_lift_cont (m : ℕ) : Continuous (liftSpin m) := by
  apply continuous_matrix
  intro i j
  exact continuous_finsetProd univ (fun t _ => (show Continuous (fun g : SU => g.val) from continuous_subtype_val).matrix_elem (i t) (j t))

end Charge

#print axioms Charge.spin_entry
#print axioms Charge.spin_mul
#print axioms Charge.spin_inv
#print axioms Charge.spin_lift_cont

end YMCS.Torus.WilsonLoop.Time
