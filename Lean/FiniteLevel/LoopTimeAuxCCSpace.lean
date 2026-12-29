import LoopTimeAuxCCProfiles
/-!
# Transverse homogeneity of the full finite profiles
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

variable (e : (N 2).val = n+1)

variable (x y : Base N) (p q : Bool) (s t : T n)

open Track Interlace
variable {β : ℝ} {f : T n → Links N → ℂ}

open Beam

def spaceShift := Plane.point e (x,0)

lemma space_address :
    Rigid.addr (spaceShift e x) (Plane.point e (0,t)) = Plane.point e (x,t) := by
  have d : Plane.clock e 0 = 0 := by
    apply ZMod.val_injective
    simp [Plane.clock_val]
  funext i
  fin_cases i <;> simp [Rigid.addr,spaceShift,Plane.point,Plane.join,d]

lemma space_phase :
    Rigid.phase (spaceShift e x) (Plane.point e (0,t)) = 1 := by
  rw [Rigid.phase,Fin.prod_univ_three]
  change Rigid.crossing 0 x.1 * Rigid.crossing 0 x.2 *
    Rigid.crossing (Plane.clock e t) (Plane.clock e 0) = _
  simp [Rigid.crossing,Plane.clock_val,e,t.isLt,x.1.val_lt,x.2.val_lt]

lemma space_path (U : Field N) (a b : ℕ) :
    pathFrom (line e (Rigid.slide (spaceShift e x) U)) a b 0 =
      pathFrom (line e U) a b x := by
  induction b with
  | zero => rfl
  | succ r ih =>
    rw [pathFrom,pathFrom,Pi.mul_apply,Pi.mul_apply,ih]
    simp only [Plane.line,Rigid.slide,space_address]

theorem space_profile (U : Field N) :
    Track.opened e 0 p p 0 t (Rigid.slide (spaceShift e x) U) =
      Track.opened e x p p 0 t U := by
  rw [Track.opened,Track.opened,physical_identity,physical_identity,forward_arc,forward_arc,
    move_arc,space_phase,space_phase,space_address,space_address,space_path,one_mul,one_mul]

theorem site_profile (β : ℝ) (k : ℕ) :
    Beam.profile e p x β k t = Beam.profile e p 0 β k t := by
  change plain β k (Track.opened e x p p 0 t) = plain β k (Track.opened e 0 p p 0 t)
  rw [plain_slide (spaceShift e x) β k (opened_cont e 0 p t)]
  simp only [space_profile]

theorem site_reverse (β : ℝ) (k : ℕ) :
    Beam.reverseProfile e p x β k t = Beam.reverseProfile e p 0 β k t := by
  have h := site_profile e x (!p) t.rev β k
  simpa only [pair_reflection,Bool.not_not,Fin.rev_rev] using h

end Aux
end Charge

#print axioms Charge.Aux.space_profile
#print axioms Charge.Aux.site_profile
#print axioms Charge.Aux.site_reverse

end YMCS.Torus.WilsonLoop.Time
