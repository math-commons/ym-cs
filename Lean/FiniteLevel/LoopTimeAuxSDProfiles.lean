import LoopTimeAuxSDAll
/-!
# An exact sum rule and a uniform nonzero endpoint on every cube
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

open Beam
variable {m : ℕ+} {β : ℝ}

theorem cube_profiles (e : m.val = n+1) (d : EvenBox (fun _ => m)) (b : 1 ≤ β) (k : ℕ) :
    let N : Shape := fun _ => m
    2 * (Beam.profile (N:=N) e true 0 β k 0 +
        reverseProfile (N:=N) e false 0 β k (Fin.last n)) +
    3 * (Beam.profile (N:=N) e false 0 β k 0 +
        reverseProfile (N:=N) e true 0 β k (Fin.last n)) = 4 := by
  dsimp only
  rw [← scalar_profile,← axial_profile,mul_neg,← sub_eq_add_neg]
  exact cube_equation d b k

lemma endpoint_floor {A B C D : ℂ} (h : 2*(A+B) + 3*(C+D) = 4) :
    2/5 ≤ A.re ∨ 2/5 ≤ B.re ∨ 2/5 ≤ C.re ∨ 2/5 ≤ D.re := by
  have a := congrArg Complex.re h
  norm_num [Complex.mul_re] at a
  by_contra! q
  linarith [q.1,q.2.1,q.2.2.1,q.2.2.2]

end Aux
end Charge

#print axioms Charge.Aux.cube_profiles
#print axioms Charge.Aux.endpoint_floor

end YMCS.Torus.WilsonLoop.Time
