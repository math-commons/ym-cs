import LoopTimeChargeDirect
/-!
# The transported direct determinant insertion on independent rows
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

variable {x : Base N} (f : Probe x m)

def direct (β : ℝ) (j k : ℕ) (t : ℝ) (b : Ribbon N n × Line N) :=
  f.fn (closing b.2 b.1.2) * (kernel (Bridge.rotate src dst) (bond β j) b.1.1 b.1.2 *
    frozen β j k b.1.1 (twist (pin x t) (follow b.2 b.1.2) b.1.2))

lemma direct_cont (p : 0 ≤ β) (j k : ℕ) (t : ℝ) :
    Continuous (direct (n:=n) f β j k t) := by
  have a : Continuous (fun b : Ribbon N n × Line N => (b.2,b.1.2)) := by fun_prop
  have u := kernel_cont (n:=n) (act:=Bridge.rotate (src (N:=N)) dst) (K:=bond β j) (rotate_continuous src dst) (bond_continuous β j)
  have w : Continuous (fun b : Ribbon N n × Line N =>
      (b.1.1,twist (pin x t) (follow b.2 b.1.2) b.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk ((physical_twist_cont (n:=n) (pin x t)).comp
      (f:=fun b : Ribbon N n × Line N => (b.2,b.1.2)) a)
  have y := (frozen_cont (N:=N) (n:=n) p j k).comp
    (f:=fun b : Ribbon N n × Line N =>
      (b.1.1,twist (pin x t) (follow b.2 b.1.2) b.1.2)) w
  exact (f.type.cont.comp (closing_cont (n:=n) |>.comp (f:=fun b : Ribbon N n × Line N => (b.2,b.1.2)) a)).mul
    ((u.comp continuous_fst).mul y)

end Charge

#print axioms Charge.direct_cont

end YMCS.Torus.WilsonLoop.Time
