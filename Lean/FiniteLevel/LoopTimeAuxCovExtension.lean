import LoopTimeAuxSwap
/-!
# Covariance extends through singular spatial pivots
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

variable {A B C D W : Mat I} (u : Wᴴ*W=1) (v : W*Wᴴ=1)
  (h : A*W=W*B) (r : C*W=W*D) (a : IsUnit A) (b : IsUnit B)

lemma cov_extend {E : Type} [Fintype E] {R : Mat E} (M : Mat I → Mat I → Mat E)
    (c : Continuous (fun r : Mat I × Mat I => M r.1 r.2))
    (unit : ∀ {P Q : Mat I}, P*W=W*Q → IsUnit P → IsUnit Q → M P C * R = R * M Q D)
    (eq : A*W=W*B) (s : A.PosSemidef) (t : B.PosSemidef) : M A C * R = R * M B D := by
  let N (B : Mat I) (z : ℝ) := B + z • (1:Mat I)
  have cn (B : Mat I) : Continuous (N B) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have cm (B C : Mat I) : Continuous (fun z => M (N B z) C) :=
    c.comp (f:=fun z => (N B z,C)) ((cn B).prodMk continuous_const)
  have z (B : Mat I) : N B 0 = B := by simp [N]
  rw [← z A,← z B]
  apply (isClosed_eq ((cm A C).matrix_mul (continuous_const (y:=R)))
    (continuous_const.matrix_mul (cm B D))).mem_of_tendsto
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds)
  refine eventually_mem_nhdsWithin.mono fun y hy => unit (P:=N A y) (Q:=N B y) ?_
    (SliceWeight.loosen _ s hy).isUnit (SliceWeight.loosen _ t hy).isUnit
  simp [N,Matrix.add_mul,Matrix.mul_add,eq]

end Aux
end Charge

#print axioms Charge.Aux.cov_extend

end YMCS.Torus.WilsonLoop.Time
