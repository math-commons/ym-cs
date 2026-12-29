import OrientedGrid
/-!
# Equality of gauge products under a change of cut
When one edge direction is reversed, rotate the basepoint and reverse
the plaquette. Both changes preserve its Wilson polynomial.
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
variable {d : Steps S} {D : Steps T} {p : Rigid.Order} {v : Axis → Bool}

namespace Change
variable (a : Change d D p v)

section
omit [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

lemma same_face (U : Links T) (x : S) {i j : Axis}
    (b : v i = false) (c : v j = false) :
    face d (a.field U) x i j = face D U (a.site x) (p i) (p j) := by
  rw [face,face,a.advance _ _ b,a.advance _ _ c]
  simp only [a.forward U _ b,a.forward U _ c]

lemma flipped (U : Links T) (β : ℝ) (n : ℕ) (x : S) {i j : Axis}
    (b : v i = true) (c : v j = false) :
    plaquette β n (face d (a.field U) x i j) =
      plaquette β n (face D U (a.site (d x i)) (p i) (p j)) := by
  rw [← Plane.plaquette_reverse β n (face D U _ _ _)]
  have z (A B C D : SU) :
      plaquette β n (A⁻¹ * B * C * D⁻¹) = plaquette β n ((A * D * C⁻¹ * B⁻¹)⁻¹) := by
    have e : (A⁻¹ * B * C * D⁻¹).val.trace = (B*C*D⁻¹*A⁻¹).val.trace := by
      rw [su_cyclic (B*C*D⁻¹) A⁻¹]
      simp only [mul_assoc]
    simp only [_root_.mul_inv_rev,inv_inv,plaquette,shiftCost,e]
    simp only [mul_assoc]
  rw [face,face,a.back _ _ b,a.advance _ _ c,a.reverse _ _ b,a.reverse _ _ b,
    a.forward _ _ c,a.forward _ _ c,inv_inv,a.parallel x i j b]
  exact z _ _ _ _

end

omit [DecidableEq S] [DecidableEq T] in
lemma pair_product (U : Links T) (β : ℝ) (n : ℕ) {i j : Axis} (c : v j = false) :
    (∏ x, plaquette β n (face d (a.field U) x i j)) =
    ∏ y, plaquette β n (face D U y (p i) (p j)) := by
  cases b : v i with
  | false =>
    exact Fintype.prod_equiv a.site _ _ (fun x => congrArg _ (a.same_face U x b c))
  | true =>
    let e := Equiv.ofBijective (fun x => d x i) (a.bijective i b)
    exact Fintype.prod_equiv (e.trans a.site) _ _ (fun x => a.flipped U β n x b c)

omit [DecidableEq S] [DecidableEq T] in
theorem gauge_eq (o : ∀ i j, v i = true → v j = true → i = j)
    (U : Links T) (β : ℝ) (n : ℕ) :
    gauge d β n (a.field U) = gauge D β n U := by
  let r (i j : Axis) := ∏ y, plaquette β n (face D U y i j)
  have e (i j : Axis) : r i j = r j i :=
    prod_congr rfl fun y _ => face_reverse D β n U y i j
  rw [gauge,gauge,Finset.prod_comm,Finset.prod_comm (f:=fun (x : T) i =>
    plaquette β n (face D U x (i+1) (i+2))),← Rigid.cycle r e p]
  apply prod_congr rfl
  intro i _
  cases b : v (i+2) with
  | false => exact a.pair_product U β n b
  | true =>
    have c : v (i+1) = false := by
      cases z : v (i+1) with
      | false => rfl
      | true => exact (show i+1 ≠ i+2 by fin_cases i <;> decide) (o _ _ z b) |>.elim
    rw [e]
    exact (prod_congr rfl fun x _ => face_reverse _ _ _ _ x _ _).trans
      (a.pair_product U β n c)

end Change
end Lattice

#print axioms Lattice.Change.same_face
#print axioms Lattice.Change.flipped
#print axioms Lattice.Change.pair_product
#print axioms Lattice.Change.gauge_eq

end FiveBox
end YMCS.Marked.FiniteLevel
