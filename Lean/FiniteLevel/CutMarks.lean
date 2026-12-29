import BoundaryBound
/-!
# Link and plaquette defects as scalar insertions
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

open Vacuum Vacuum.Comparison
def spans (p : Bool) (i d : Axis) : Bool :=
  if p then decide (i ≠ d) else decide (i = d)

def mark (p : Bool) (e : Place N) (U : Field N) :=
  defect (if p then face U e.1 (e.2+1) (e.2+2) else U e)

lemma mark_cont (p : Bool) (e : Place N) : Continuous (mark p e) := by
  cases p
  · exact defect_continuous.comp (continuous_apply e)
  · exact defect_continuous.comp (face_continuous _ _ _)

lemma mark_nn (p : Bool) (e : Place N) (U : Field N) : 0 ≤ mark p e U :=
  Decimation.defect_nn _

namespace Cut
variable (c : Cut N)

def reflectMark (p : Bool) (e : Place N) := (c.foot (spans p e.2 c.axis) e.1,e.2)

lemma reflectMark_twice (p : Bool) (e : Place N) : c.reflectMark p (c.reflectMark p e) = e := by
  simp [reflectMark,foot_foot]

lemma cross_face (U : Field N) (x : Site N) {j : Axis} (h : j ≠ c.axis) :
    defect (face (c.mirror U) x c.axis j) =
      defect (face U (c.foot true x) c.axis j) := by
  rw [← inverse_charge (face U _ _ _),← LocalDet.spin_defect (U (c.foot true x,c.axis))]
  unfold LocalDet.spinUp face
  rw [normal,c.parallel _ _ h,normal,c.parallel _ _ h,
    show Torus.step (Torus.step x j) c.axis = Torus.step (Torus.step x c.axis) j from
      add_right_comm _ _ _,c.image_step _ h]
  simp only [foot,↓reduceIte,image_back]
  congr 1
  group

lemma pair_face (U : Field N) (x : Site N) {i j : Axis} (hi : i ≠ c.axis) (hj : j ≠ c.axis) :
    face (c.mirror U) x i j = face U (c.foot false x) i j := by
  rw [face,face,c.parallel _ _ hi,c.parallel _ _ hj,c.parallel _ _ hi,c.parallel _ _ hj,
    c.image_step _ hi,c.image_step _ hj]
  rfl
end Cut

end SiteCut

#print axioms SiteCut.mark_cont
#print axioms SiteCut.mark_nn
#print axioms SiteCut.Cut.reflectMark_twice
#print axioms SiteCut.Cut.cross_face
#print axioms SiteCut.Cut.pair_face

end FiveBox
end YMCS.Marked.FiniteLevel
