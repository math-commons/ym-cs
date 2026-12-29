import LoopStepSuppressed
import LoopTimeChargeOpFusion
/-!
# Finite signed character responses force scalar compression on the whole support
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

namespace Step
open Reference Vacuum.Forest

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
open Charge Transfer
variable {S : Grid.Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model S E} {i : ℕ}

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ}

/-- Normalized character responses at zero with two arbitrary delayed histories. -/
def Isolated (G : Grid I) (f : Filter I) (k i : ℕ) : Prop :=
  ∀ n : ℕ, ∀ x y : History, Suppressed f
    (middleSample G k i (later 1 x) (later 1 y) (wilsonPoly (n+1)))

/-- The positive-time compression annihilates every nonconstant character. -/
def Haar (A : Model S E) (i : ℕ) : Prop :=
  ∀ n : ℕ, compress A.flow (modeOp A i (n+1)) = 0

theorem Isolated.haar [f.NeBot] (u : Isolated G f k i) (h : G.HasLimit f k S)
    (A : Model S E) : Haar A i := by
  intro n
  let m := n+1
  have z : compress A.flow (operator A i (wilsonPoly m)) = 0 :=
    compress_ext A _ (fun x y => tendsto_nhds_unique (middle_limit A h i _ _ _) (u n x y).zero)
  rw [wilsonPoly,operator,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
    one_mul] at z
  have b : ((m:ℂ)+1)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show m+1 ≠ 0 by omega))
  apply ContinuousLinearMap.ext
  intro x
  have v := DFunLike.congr_fun z x
  rw [compress_apply,_root_.smul_apply,map_smul,_root_.zero_apply] at v
  exact (smul_eq_zero.mp v).resolve_left b

theorem Haar.contact (u : Haar A i) (n : ℕ) (x : Transfer.support A.flow) :
    modeOp A i (n+1) x ∈ Transfer.contact A.flow := by
  have z : Transfer.project A.flow (modeOp A i (n+1) x) = 0 := DFunLike.congr_fun (u n) x
  change A.flow.T 1 _ = 0
  rw [← propagate_project _ zero_lt_one,z,Submodule.coe_zero,map_zero]

theorem Haar.no_return (u : Haar A i) (n : ℕ) (x : Transfer.support A.flow)
    {t : ℝ≥0} (a : 0 < t) : A.flow.T t (modeOp A i (n+1) x) = 0 :=
  kill_all A.flow (s:=1) (u.contact n x) a

end Step

#print axioms Step.Isolated.haar
#print axioms Step.Haar.contact
#print axioms Step.Haar.no_return

end YMCS.Torus.WilsonLoop.Time
