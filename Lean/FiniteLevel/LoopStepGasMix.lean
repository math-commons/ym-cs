import LoopStepGasShift
/-!
# Exact scalar normalization, commutation and deletion of one matrix tensor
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

namespace Gas
variable {E V κ : Type} [Fintype κ]

namespace Piece

def step (A : Piece E V κ) (z : ℂ) (f : Reading E V) :=
  Complex.exp (-(z*A.scalar)) • (f + z • A.act f)

def bracket (A : Piece E V κ) (f : Reading E V) :=
  A.act f - A.scalar • f

theorem step_zero (A : Piece E V κ) (f : Reading E V) :
    A.step 0 f = f := by
  simp [step]

theorem step_add (A : Piece E V κ) (z : ℂ) (f g : Reading E V) :
    A.step z (f+g) = A.step z f + A.step z g := by
  rw [step,step,step,act_add,smul_add z,add_add_add_comm,smul_add]

theorem step_sub (A : Piece E V κ) (z : ℂ) (f g : Reading E V) :
    A.step z (f-g) = A.step z f - A.step z g := by
  rw [step,step,step,act_sub,smul_sub z,sub_add_sub_comm,smul_sub]

theorem step_smul (A : Piece E V κ) (z w : ℂ) (f : Reading E V) :
    A.step z (w • f) = w • A.step z f := by
  rw [step,step,act_smul,smul_comm z,← smul_add,smul_comm]

theorem act_step (A D : Piece E V κ) (z : ℂ) (f : Reading E V) :
    A.act (D.step z f) = D.step z (A.act f) := by
  rw [step,step,act_smul,act_add,act_smul,act_comm]

theorem step_bracket (A D : Piece E V κ) (z : ℂ) (f : Reading E V) :
    A.step z (D.bracket f) = D.bracket (A.step z f) := by
  rw [bracket,bracket,step_sub,step_smul,act_step]

theorem step_comm (A D : Piece E V κ) (z w : ℂ) (f : Reading E V) :
    A.step z (D.step w f) = D.step w (A.step z f) := by
  conv_lhs => rw [step,act_step,← step_smul,← step_add,← step_smul]
  rfl

theorem step_same (A : Piece E V κ) (z w : ℂ) (f : Reading E V) :
    A.step z (A.step w f) = A.step (z+w) f := by
  rw [step,act_step]
  simp only [step,act_nil,smul_zero,add_zero]
  rw [smul_comm z,← smul_add,smul_smul,add_mul,neg_add,Complex.exp_add,add_smul,
    add_assoc,add_comm (w • _)]

theorem delete (A : Piece E V κ) (z : ℂ) (f : Reading E V) :
    A.step z f = Complex.exp (-(z*A.scalar)) • f + z • A.act (A.step z f) := by
  rw [act_step]
  simp only [step,act_nil,smul_zero,add_zero,smul_add]
  rw [smul_comm]

theorem exact_change (A : Piece E V κ) (z w : ℂ) (f : Reading E V) :
    A.step (z+w) f =
        Complex.exp (-(w*A.scalar)) • A.step z f + w • A.act (A.step (z+w) f) := by
  rw [add_comm z w,← step_same]
  exact A.delete _ _

end Piece
end Gas

end Step

#print axioms Step.Gas.Piece.step_comm
#print axioms Step.Gas.Piece.step_same
#print axioms Step.Gas.Piece.step_bracket
#print axioms Step.Gas.Piece.delete
#print axioms Step.Gas.Piece.exact_change

end YMCS.Torus.WilsonLoop.Time
