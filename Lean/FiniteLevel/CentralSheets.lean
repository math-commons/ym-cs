import FiniteLattice
/-!
# Flat central signs by a linkwise change of variables
The seams used here are constant along the other positive hops.
Their contributions cancel around each oriented plaquette.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Lattice
open Matrix MeasureTheory Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexConjugate
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

def minus : SU := by
  refine ⟨-(1 : Matrix Color Color ℂ),mem_specialUnitaryGroup_iff.mpr
    ⟨mem_unitaryGroup_iff.mpr ?_,?_⟩⟩
  · simp
  simp [det_neg,Color]

def sign (v : ℂ) : SU := if v = 1 then 1 else minus
def sheet (z : Signs S) : Links S := fun e => sign (z e.1 e.2)

lemma central (v : ℂ) (a : SU) : Commute (sign v) a := by
  unfold sign
  split
  · exact Commute.one_left _
  show minus * a = a * minus
  apply Subtype.ext
  change -(1 : Matrix Color Color ℂ) * a.val = a.val * -(1 : Matrix Color Color ℂ)
  simp

lemma enters {v : ℂ} (h : v = 1 ∨ v = -1) (a : SU) (i k : Color) :
    (sign v * a).val i k = v * a.val i k := by
  rcases h with e|e
  · simp [sign,e]
  subst v
  rw [sign,if_neg (by norm_num : (-1:ℂ) ≠ 1)]
  change (-(1 : Matrix Color Color ℂ) * a.val) i k = _
  simp

lemma cancel_face (u v : ℂ) (a b c d : SU) :
    sign u * a * (sign v * b) * (sign u * c)⁻¹ * (sign v * d)⁻¹ =
      a * b * c⁻¹ * d⁻¹ := by
  have pair (s t : ℂ) (a b : SU) :
      sign s * a * (sign t * b) = sign s * sign t * (a*b) := by
    rw [mul_assoc,← mul_assoc a,(central t a).symm.eq,mul_assoc,mul_assoc]
  rw [mul_assoc,← _root_.mul_inv_rev,pair u v a b,pair v u d c,(central v (sign u)).eq,_root_.mul_inv_rev]
  have z := (central u (a*b*(d*c)⁻¹)).mul_left (central v _)
  rw [← mul_assoc,mul_assoc (sign u * sign v),z.eq,mul_inv_cancel_right,
    _root_.mul_inv_rev,← mul_assoc]

structure Sheet (d : Steps S) (z : Signs S) : Prop where
  values : ∀ x i, z x i = 1 ∨ z x i = -1
  parallel : ∀ x i j, i ≠ j → z (d x i) j = z x j

variable {d : Steps S} {z : Signs S}

omit [Fintype S] [DecidableEq S] in
lemma Sheet.face_eq (h : Sheet d z) (U : Links S) (x : S)
    (i j : Axis) (v : i ≠ j) : face d (sheet z * U) x i j = face d U x i j := by
  simp only [face,Pi.mul_apply,sheet,h.parallel _ _ _ v,h.parallel _ _ _ v.symm]
  exact cancel_face _ _ _ _ _ _

omit [DecidableEq S] in
lemma Sheet.gauge_eq (h : Sheet d z) (β : ℝ) (n : ℕ) (U : Links S) :
    gauge d β n (sheet z * U) = gauge d β n U := by
  refine prod_congr rfl fun x _ => prod_congr rfl fun i _ => ?_
  rw [h.face_eq _ _ _ _ (by fin_cases i <;> decide)]

end Lattice

#print axioms Lattice.central
#print axioms Lattice.enters
#print axioms Lattice.cancel_face
#print axioms Lattice.Sheet.face_eq
#print axioms Lattice.Sheet.gauge_eq

end FiveBox
end YMCS.Marked.FiniteLevel
