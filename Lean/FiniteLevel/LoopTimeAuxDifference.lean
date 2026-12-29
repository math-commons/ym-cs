import LoopTimeAuxAll
/-!
# Open fermion response at arbitrary times including singular pivots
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

open WilsonSlice
variable (B C W : T n → Mat I) (x y : X I) (s t : T n)

def readCofactor :=
  lineTrace B C W (pulseAt s (leftAt x (W s))) (pulseAt s (rightAt x))
    (pulseAt t (bra y))

def readFree := lineTrace B C W 0 0 0

variable (e : Even (Fintype.card I)) (d : ∀ t, (W t).det=1)
    (r : ∀ t, W t * (W t)ᴴ = 1) (h : ∀ t, (B t).PosSemidef)
include e d r h

lemma read_free : readFree B C W = 2*(GaugeTime.raw B C W).det := by
  rw [readFree,← source_identity _ _ _ _ _ _ e d r h]
  have z {J K : Type} : blockDiagonal (fun _ : T n => (0 : Matrix J K ℂ)) = 0 :=
    blockDiagonal_zero
  simp only [sourceDet,markedCycle,V,Pi.zero_apply,Matrix.mul_zero,z,sub_zero,Matrix.zero_mul,
    add_zero]
  rfl

theorem cofactor_identity :
    readCofactor B C W x y s t - readFree B C W =
      2*sign s t * (GaugeTime.raw B C W).adjugate (y,t) (x,s) := by
  rw [read_free B C W e d r h,readCofactor,← source_identity _ _ _ _ _ _ e d r h]
  change 2 * (sourced B C W x y s t).det - _ = _
  rw [reorder_entry _ _ _ _ _ _ _ r]
  ring

theorem cofactor_norm :
    ‖(GaugeTime.raw B C W).adjugate (y,t) (x,s)‖ =
      ‖readCofactor B C W x y s t - readFree B C W‖ := by
  rw [cofactor_identity _ _ _ _ _ _ _ e d r h,norm_mul,norm_mul,sign_abs]
  norm_num

end Aux
end Charge

#print axioms Charge.Aux.read_free
#print axioms Charge.Aux.cofactor_identity
#print axioms Charge.Aux.cofactor_norm

end YMCS.Torus.WilsonLoop.Time
