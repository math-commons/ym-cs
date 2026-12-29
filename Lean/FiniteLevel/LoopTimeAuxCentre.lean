import LoopTimeAuxMove
/-!
# Covariance of center and corner matrices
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

lemma adj_swap {A B D : Mat I} (u : Dᴴ*D=1) (v : D*Dᴴ=1) (h : A*D=D*B) :
    Aᴴ*D = D*Bᴴ := by
  have a := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_mul] at a
  calc
    Aᴴ*D = D * (Dᴴ * Aᴴ) * D := by rw [← Matrix.mul_assoc,v,Matrix.one_mul]
    _ = D * Bᴴ := by rw [a,Matrix.mul_assoc,Matrix.mul_assoc,u,Matrix.mul_one]

lemma starred (i : Fin 2) : Covariant (N:=N) colour (fun X => (Plane.A X i)ᴴ) :=
  fun g X => adj_swap (colour_unit g).1 (colour_unit g).2 (move_covariant i g X)

lemma centre : Covariant (N:=N) colour Plane.B := by
  intro g X
  simp only [Plane.B,Bridge.center,LatticeTrace.spatial,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one]
  rw [move_covariant 0 g X,move_covariant 1 g X,starred 0 g X,starred 1 g X]

lemma corner_turn : Covariant (N:=N) colour Plane.C := by
  intro g X
  simp only [Plane.C,corner,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul]
  rw [move_covariant 0 g X,move_covariant 1 g X,starred 0 g X,starred 1 g X]

end Aux
end Charge

#print axioms Charge.Aux.adj_swap
#print axioms Charge.Aux.starred
#print axioms Charge.Aux.centre
#print axioms Charge.Aux.corner_turn

end YMCS.Torus.WilsonLoop.Time
