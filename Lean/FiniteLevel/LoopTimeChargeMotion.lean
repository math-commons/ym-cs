import LoopTimeChargeBend
/-!
# Motion on the positive-time subspace is seen by one curvature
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
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

open Transfer CommonTime

omit [CompleteSpace E] in
theorem motion_iff (D : Flow E) (u : Function.Injective (D.T 1)) (x : E) :
    ¬ invariant D x ↔ 0 < CommonTime.energy D x 2 := by
  have y : CommonTime.energy D x 2 = ‖D.T 1 (CommonTime.delta D x)‖^2 := by simpa using energy_square D x 1
  rw [y]
  constructor
  · intro b
    refine pow_pos (norm_pos_iff.mpr fun p => b (invariant_of_one _ ?_)) _
    have w := u (p.trans (map_zero _).symm)
    exact (sub_eq_zero.mp w).symm
  intro p z
  rw [delta,z,sub_self,map_zero,norm_zero] at p
  norm_num at p

omit [CompleteSpace E] in
theorem motion_active (D : Flow E) (x : E) (p : ¬ invariant D x) : CommonTime.Active D :=
  ⟨_,delta_excited D x,fun z => p (invariant_of_one _ (sub_eq_zero.mp z).symm)⟩

end Charge

#print axioms Charge.motion_iff
#print axioms Charge.motion_active

end YMCS.Torus.WilsonLoop.Time
