import WeaveHit
import TrackCyclic
/-!
# Shift the last spin insertion across the seam and reduce to two commuting endpoint maps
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

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


open Charge.Aux

variable {n : ℕ} [DecidableEq I]
variable (p : Bool) (s t : Aux.T n) {V H : Mat I}

lemma read_rotate (W M : Aux.T n → Mat I) (V H : Mat I) :
    readOp W M p s t V H =
    trace (Bridge.product fun i => W i * (before p s V i * M i * after p s t V H i)) := by
  rw [readOp,advance]
  cases p <;> simp [before,after,tick,Matrix.mul_assoc]

lemma hit_comm (i : Aux.T n) {A : Mat I} (a : Commute V A) :
    Commute (hit s V i) A := by
  unfold hit
  split
  · exact a
  exact Commute.one_left _

lemma start_comm (i : Aux.T n) {A : Mat I} (a : Commute V A) :
    Commute (before p s V i) A := by
  unfold before
  split
  · exact Commute.one_left _
  exact hit_comm _ _ a

lemma stop_comm (i : Aux.T n) {A : Mat I} (a : Commute V A) (b : Commute H A) :
    Commute (after p s t V H i) A := by
  refine Commute.mul_left ?_ (hit_comm _ _ b)
  split
  · exact hit_comm _ _ a
  exact Commute.one_left _

#print axioms read_rotate
#print axioms start_comm
#print axioms stop_comm

end Track
end YMCS.Torus.WilsonLoop.Time
