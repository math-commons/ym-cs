import ColourEstimate
/-!
# Shortest words on a rectangular torus and the centered parallel frame
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Vacuum (defect)
open Ward.Path RootCount

open Vacuum.Forest
open LatticePaths

def counts (o x : Site N) : Fold.Pair :=
  (fun i => (Ward.Path.offset o x i).toNat, fun i => (-(Ward.Path.offset o x i)).toNat)

def path (o x : Site N) := Fold.word (counts o x)

lemma counts_sub (o x : Site N) (i : Axis) :
    ((counts o x).1 i : ZMod (N i).val) - ((counts o x).2 i : ZMod (N i).val) =
      x i - o i := by
  have h : ((counts o x).1 i : ℤ) - ((counts o x).2 i : ℤ) = Ward.Path.offset o x i := by
    unfold counts
    simp only
    omega
  have t := congrArg (fun k : ℤ => (k : ZMod (N i).val)) h
  simp only [Int.cast_sub,Int.cast_natCast,Ward.Path.offset,ZMod.coe_valMinAbs] at t
  exact t

theorem arrives (U : Field N) (o x : Site N) : (links U).endAt o (path o x) = x := by
  rw [path,Fold.word_end,Fold.finish]
  funext i
  rw [Pi.sub_apply,Pi.add_apply,add_sub_assoc,counts_sub]
  abel

lemma counts_add (o x : Site N) (i : Axis) :
    (((counts o x).1 i):ℝ) + ((counts o x).2 i:ℝ) = ((Ward.Path.offset o x i).natAbs:ℝ) := by
  norm_cast
  simp only [counts]
  omega

theorem shortest (o x : Site N) :
    ((path o x).length:ℝ) = dist (locate x) (locate o) := by
  change _ = |(1:ℝ)| * Ward.Path.length x o
  rw [abs_one,one_mul,Ward.Path.length,Fin.sum_univ_three]
  simp only [path,Fold.word,Fold.row,Fold.axis,List.length_append,List.length_map,
    List.length_replicate,Nat.cast_add,← counts_add]
  ring

def frame (U : Field N) (o x : Site N) := (links U).along o (path o x)

lemma frame_center (U : Field N) (o : Site N) : frame U o o = 1 := by
  have h := shortest o o
  rw [dist_self,Nat.cast_eq_zero,List.length_eq_zero_iff] at h
  rw [frame,h,Links.along]

end LocalDet

#print axioms LocalDet.counts_sub
#print axioms LocalDet.arrives
#print axioms LocalDet.counts_add
#print axioms LocalDet.shortest
#print axioms LocalDet.frame_center

end FiveBox
end YMCS.Marked.FiniteLevel
