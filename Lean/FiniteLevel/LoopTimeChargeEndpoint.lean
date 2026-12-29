import LoopTimeChargeSharp
/-!
# Initial segments of the temporal Wilson line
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

lemma one_more (U : Field N) (x : Site N) (i : Axis) (j : ℕ) :
    (Torus.links U).along x (forward i (j+1)) =
      (Torus.links U).along x (forward i j) * U ((Torus.links U).endAt x (forward i j),i) := by
  rw [show forward i (j+1) = forward i j ++ [(i,false)] by
    simp [forward,List.replicate_add],Links.join]
  simp [Links.along,Torus.links]

lemma endpoint (U : Field N) (s : Fin (n+1)) :
    (Torus.links U).endAt (Plane.join x 0) (forward 2 s.val) = point e (x,s) := by
  rw [Links.endAt,forward_shift]
  funext i
  fin_cases i
  · simp [Plane.point,Plane.join]
  · simp [Plane.point,Plane.join]
  · change (0:ZMod _) + s.val • (1 : ZMod (N 2).val) = Plane.clock e s
    rw [zero_add,nsmul_eq_mul,mul_one,← Plane.clock_val e s,ZMod.natCast_zmod_val]

end Charge

#print axioms Charge.one_more
#print axioms Charge.endpoint

end YMCS.Torus.WilsonLoop.Time
