import LoopTimeRegular
import MirrorFlag
/-!
# The temporal Wilson ribbon and its actual set of plaquette witnesses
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

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

open scoped Matrix.Norms.L2Operator

def spot (x : Site N) (d : Dir) : Place N :=
  (if d.2 then x-Pi.single d.1 1 else x,if d.1 = 0 then 1 else 0)

def flags (x : Site N) : List Dir → Finset (Place N)
  | [] => ∅
  | d :: w => insert (spot x d) (flags (x + (links (1 : Field N)).shift d) w)

lemma flags_card (x : Site N) (w : List Dir) : (flags x w).card ≤ w.length := by
  induction w generalizing x with
  | nil => simp [flags]
  | cons d w ih =>
    rw [flags,List.length_cons]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)

set_option maxHeartbeats 550000 in
lemma one_face (p : 0 < r) (U : Field N) (x : Site N) (i : Axis)
    (h : SiteCut.mark true (spot x (i,false)) U < 2*r) :
    (links U).plaquette op x (i,false) (2,false) ≤ Real.sqrt (4*r) := by
  have s (g : SU) (w : Vacuum.defect g < 2*r) : ‖g.val-1‖ ≤ Real.sqrt (4*r) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [wilson_norm]
    unfold Vacuum.defect at w
    linarith only [w]
  rcases (by decide : ∀ j : Axis, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
  · rw [exchange,forward_face]
    simp only [SiteCut.mark,spot,if_true,Bool.false_eq_true,if_false,
      show (1:Axis)+1 = 2 by decide,show (1:Axis)+2 = 0 by decide] at h
    exact s _ h
  · rw [forward_face]
    simp only [SiteCut.mark,spot,if_true,Bool.false_eq_true,if_false,
      show (1:Axis) ≠ 0 by decide,zero_add] at h
    exact s _ h
  rw [Links.plaquette,InvariantDistance.zero]
  exact Real.sqrt_nonneg _

lemma one_step (p : 0 < r) (U : Field N) (x : Site N) (d : Dir)
    (h : SiteCut.mark true (spot x d) U < 2*r) :
    (links U).plaquette op x d (2,false) ≤ Real.sqrt (4*r) := by
  rcases d with ⟨i,b⟩
  cases b
  · exact one_face p _ _ _ h
  rw [show (i,true) = (links U).rev (i,false) by rfl,Links.flip,exchange]
  exact one_face p _ _ _ h

abbrev tick : Site N := Pi.single 2 1

lemma walk (p : 0 < r) (U : Field N) (x : Site N) (w : List Dir)
    (h : ∀ e ∈ flags x w, SiteCut.mark true e U < 2*r) :
    op.d ((links U).along x w * U ((links U).endAt x w,2))
      (U (x,2) * (links U).along (x+tick) w) ≤ w.length * Real.sqrt (4*r) := by
  induction w generalizing x with
  | nil => simp [Links.along,Links.endAt,InvariantDistance.zero]
  | cons d w ih =>
    let y := x + (links U).shift d
    have z := ih y (fun e g => h e (mem_insert_of_mem g))
    have b := one_step p U x d (h _ (mem_insert_self _ _))
    rw [Links.start,Links.along,Links.along,mul_assoc,add_right_comm x tick]
    refine (op.triangle _
      ((links U).U x d * (U (y,2) * (links U).along (y+tick) w)) _).trans ?_
    rw [op.left,← mul_assoc,← mul_assoc,op.right,List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]
    exact add_le_add z b

end Ribbon

#print axioms Ribbon.flags_card
#print axioms Ribbon.one_face
#print axioms Ribbon.one_step
#print axioms Ribbon.walk

end YMCS.Torus.WilsonLoop.Time
