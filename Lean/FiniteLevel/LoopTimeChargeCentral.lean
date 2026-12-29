import LoopTimeChargeTracks
/-!
# A site reflection through the two winding lines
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

variable {r : ℕ} (q : (N 1).val = endIndex r + 1)

def central (x : Base N) (q : (N 1).val = endIndex r + 1) : Cut N := ⟨1,x.2,r,q⟩

lemma central_height {y : Base N} (a : y.2 = x.2) (t : Fin (n+1)) :
    (central x q).height (point e (y,t)) = 0 := by
  change (y.2-x.2).val = 0
  rw [a,sub_self,ZMod.val_zero]

lemma wall_tracks (B U V : Field N) {y : Base N} (a : y.2 = x.2) :
    Tracks e ((central x q).paste B U V) B y := fun t =>
  (central x q).paste_wall B U V (point e (y,t),2) ⟨rfl,Or.inl (central_height e x q a t)⟩

lemma wall_cross (B U V : Field N) {y : Base N} (a : y.2 = x.2) :
    Crosses e ((central x q).paste B U V) B (y,0) := fun t =>
  (central x q).paste_wall B U V (point e (y,t),0) ⟨rfl,Or.inl (central_height e x q a t)⟩

end Charge

#print axioms Charge.central_height
#print axioms Charge.wall_tracks
#print axioms Charge.wall_cross

end YMCS.Torus.WilsonLoop.Time
