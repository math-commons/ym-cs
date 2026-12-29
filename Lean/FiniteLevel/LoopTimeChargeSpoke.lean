import LoopTimeChargeFee
/-!
# Four bounded columns of temporal plaquettes per twisted winding line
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

variable (e : (N 2).val = n+1)

variable (x : Base N)

def spoke (β t : ℝ) (i : Plane.Edge N) (b : Sample N) :=
  ∏ u, shiftFactor e x β t b u i * (Real.exp (-fee β t) : ℂ)

lemma spoke_bound (d : NoSelf N) (p : 0 ≤ β) (t : ℝ) (i : Plane.Edge N) (b : Sample N) :
    ‖spoke e x β t i b‖ ≤ 1 := by
  rw [spoke,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) (fun u _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_neg,
    ← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  exact local_fee e x d p _ _ _ _

lemma spoke_cont (β t : ℝ) (i : Plane.Edge N) :
    Continuous (spoke e x β t i) :=
  continuous_finsetProd _ (fun u _ => (shift_cont e x β t u i).mul continuous_const)

lemma combine (d : NoSelf N) (β t : ℝ) (b : Sample N) (u : Fin (n+1)) :
    (∏ i, shiftFactor e x β t b u i) =
    (shiftFactor e x β t b u (x,0) * shiftFactor e x β t b u (previous x 0,0)) *
    (shiftFactor e x β t b u (x,1) * shiftFactor e x β t b u (previous x 1,1)) := by
  rw [Fintype.prod_prod_type,Finset.prod_comm,Fin.prod_univ_two,incident e x d,incident e x d]

end Charge

#print axioms Charge.spoke_bound
#print axioms Charge.spoke_cont
#print axioms Charge.combine

end YMCS.Torus.WilsonLoop.Time
