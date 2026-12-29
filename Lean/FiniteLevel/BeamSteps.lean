import BeamLift
import BeamIdentity
/-!
# Matching the two adjoint gates with a powered positive transfer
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


variable [DecidableEq I] [DecidableEq J] {n : ℕ}
variable (V : Mat J) (p : Bool) (t : Aux.T n)

def markedSteps {X : Type} (M : X → Mat J) (i : Aux.T n) (x : X) :=
  before p (0:Aux.T n) V i * M x * after p 0 t V Vᴴ i

lemma summed (Y : Mat (I × J)) :
    trace (rprod (fun i =>
      repeatMat I (before p (0:Aux.T n) V i) * Y * repeatMat I (after p 0 t V Vᴴ i))) =
    pair Y (repeatMat I V) (repeatMat I V)ᴴ (delay p t) (n+1-delay p t) := by
  have a : repeatMat I (1:Mat J) = 1 := repeat_one
  simp only [before_map _ _ _ _ a,after_map _ _ _ _ _ a (fun U S => repeat_times U S),
    repeat_adj,← reverse_eq]
  exact pair_shift _ _ _ _ _

variable {X : Type} [TopologicalSpace X] {M : X → Mat J}

lemma marked_cont (h : Continuous M) (i) : Continuous (markedSteps V p t M i) :=
  (continuous_const.matrix_mul h).matrix_mul continuous_const

#print axioms summed
#print axioms marked_cont

end Beam
end YMCS.Torus.WilsonLoop.Time
