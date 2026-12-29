import LoopTimeAuxCCSite
/-!
# Exact local endpoint sum rule at every site on isotropic boxes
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
variable {m : ℕ+} {β : ℝ} (e : m.val = n+1) (d : EvenBox (fun _ => m)) (b : 1 ≤ β) (k : ℕ)
    (x : Base (fun _ => m))
include d b

theorem first_sum :
    2 * Beam.profile e true x β k 0 + 3 * Beam.profile e false x β k 0 = 2 := by
  rw [profile_origin (N:=fun _ => m) e x true,profile_origin (N:=fun _ => m) e x false]
  have q := cube_profiles e d b k
  dsimp only at q
  rw [same_scalar,same_hop] at q
  linear_combination q/2

theorem first_floor :
    2/5 ≤ (Beam.profile e true x β k 0).re ∨ 2/5 ≤ (Beam.profile e false x β k 0).re := by
  have q := congrArg Complex.re (first_sum e d b k x)
  norm_num [Complex.mul_re] at q
  by_contra! v
  linarith [v.1,v.2]

theorem first_caps :
    (Beam.profile e true x β k 0).re ≤ 1 ∧
    (Beam.profile e false x β k 0).re ≤ 2/3 := by
  have q := congrArg Complex.re (first_sum e d b k x)
  norm_num [Complex.mul_re] at q
  have h (p : Bool) := (Complex.nonneg_iff.mp (Beam.positive e p x d b k 0)).1
  constructor <;> linarith [h true,h false]

end Aux
end Charge

#print axioms Charge.Aux.first_sum
#print axioms Charge.Aux.first_floor
#print axioms Charge.Aux.first_caps

end YMCS.Torus.WilsonLoop.Time
