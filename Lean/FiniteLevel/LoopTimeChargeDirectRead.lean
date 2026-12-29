import LoopTimeChargeSource
/-!
# Exact polynomial gauge integral with the original determinant on the twisted field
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

lemma direct_value (β : ℝ) (j k : ℕ) (t : ℝ) (b : Sample N) :
    direct f β j k t ((source e b,stream e b),b.2) = f.fn (loop e b) *
      ((polynomial β j b.1:ℂ) * spinTest e x (angle t) b ^ k) := by
  have q := frozen_det e β j k (altered e x t b)
  rw [(altered_slices e x t b).1,(altered_slices e x t b).2] at q
  simp only [direct,spinTest_angle]
  rw [← show frame e b = follow b.2 (stream e b) by rfl,q]
  rw [all_faces e,prod_mul_distrib,mul_assoc]
  rfl

lemma tested_direct (p : 0 ≤ β) (j k : ℕ) (t : ℝ) :
    tested β j k n f.fn (pin x t) =
      Complex.exp ((m:ℂ)*(↑(n+1:ℕ))*angle t) *
        (∫ b, f.fn (loop e b) * ((polynomial β j b.1:ℂ) * spinTest e x (angle t) b ^ k)
          ∂lawSample N) := by
  haveI := right_invariant (upright N)
  have u := reblock e (direct_cont f p j k t)
  simp_rw [direct_value] at u
  rw [tested,← u,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  have q : Continuous (fun V : Rows (Line N) n => (X,V)) :=
    continuous_const.prodMk continuous_id
  exact direct_swap (upright N) f.type.cont
    (K:=kernel (Bridge.rotate src dst) (bond β j) X) (D:=frozen β j k X)
    ((kernel_cont (n:=n) (act:=Bridge.rotate (src (N:=N)) dst) (K:=bond β j) (rotate_continuous src dst) (bond_continuous β j)).comp
      (f:=fun V : Rows (Line N) n => (X,V)) q)
    ((frozen_cont (N:=N) (n:=n) p j k).comp (f:=fun V : Rows (Line N) n => (X,V)) q) (pin x t)
    (f.pinning _ _)

end Charge

#print axioms Charge.direct_value
#print axioms Charge.tested_direct

end YMCS.Torus.WilsonLoop.Time
