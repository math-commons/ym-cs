import WindingDirac
/-!
# Gauge factors across the translated closing bond
The cyclic basepoint of a face does not affect its plaquette polynomial.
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

omit [Fintype S] [DecidableEq S] in
lemma face_reverse (d : Steps S) (β : ℝ) (j : ℕ) (U : Links S) (x : S) (i k : Axis) :
    plaquette β j (face d U x i k) = plaquette β j (face d U x k i) := by
  rw [← Plane.plaquette_reverse β j (face d U x i k)]
  simp [face,mul_assoc]

omit [Fintype S] [DecidableEq S] in
lemma once (d : Steps S) (β : ℝ) (j : ℕ) (U : Links S) (x : S) :
    (∏ i : Axis, plaquette β j (face d U x (i+1) (i+2))) =
    (∏ i : Fin 2, plaquette β j (face d U x 2 i.castSucc)) *
      plaquette β j (face d U x 0 1) := by
  let z (i k : Axis) := plaquette β j (face d U x i k)
  rw [Fin.prod_univ_succ,Fin.prod_univ_two,Fin.prod_univ_two]
  change z 1 2 * (z 2 0 * z 0 1) = (z 2 0 * z 2 1) * z 0 1
  have a : z 1 2 = z 2 1 := face_reverse _ _ _ _ _ _ _
  rw [a,mul_left_comm,← mul_assoc]

end Lattice

namespace Winding
open MeasureTheory Matrix Torus.Bridge Torus.Vacuum.Forest.Coupling
open scoped ComplexConjugate
variable {S : Type} [Fintype S] [DecidableEq S] {d : Board.Steps S}
  {q n : ℕ} (w : Board.Drift d q) (m : ℤ)

omit [DecidableEq S] in
lemma area_face (β : ℝ) (j : ℕ) (U : Field S n) (t : Fin (n+1)) :
    Board.area d β j ((ribbon U).1 t) =
      ∏ x : S, plaquette β j (Lattice.face (grid w m n) U (x,t) 0 1) := by
  apply prod_congr rfl
  intro x _
  have a : (0 : Axis) = (0 : Fin 2).castSucc := rfl
  have b : (1 : Axis) = (1 : Fin 2).castSucc := rfl
  rw [a,b,Lattice.face,space,space]
  rfl

omit [Fintype S] [DecidableEq S] in
lemma tile_face (β : ℝ) (j : ℕ) (U : Field S n) (t : Fin (n+1)) (x : S) (i : Fin 2) :
    plaquette β j (Torus.Bridge.rotate Board.src (Board.dst d) ((ribbon U).2 t)⁻¹
      ((ribbon U).1 t) (x,i) * (Board.nextLinks w m (ribbon U) t (x,i))⁻¹) =
    plaquette β j (Lattice.face (grid w m n) U (x,t) 2 i.castSucc) := by
  rw [Lattice.face_reverse]
  simp only [Torus.Bridge.rotate,Board.src,Board.dst,ribbon,Pi.inv_apply,inv_inv,
    Lattice.face,time,space]
  have z (a b c d : SU) :
      ((a⁻¹*b*c)*d⁻¹).val.trace = (b*c*d⁻¹*a⁻¹).val.trace := by
    rw [su_cyclic (b*c*d⁻¹) a⁻¹]
    simp only [mul_assoc]
  simp only [plaquette,shiftCost,z]
  rfl

end Winding

#print axioms Lattice.face_reverse
#print axioms Lattice.once
#print axioms Winding.area_face
#print axioms Winding.tile_face

end FiveBox
end YMCS.Marked.FiniteLevel
