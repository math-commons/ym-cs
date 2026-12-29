import CompactTree
import PatchContinuity
import TorusObservables
import LocalPrediction
/-!
# Fundamental Wilson loops on the compact YM–CS regulator
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

/-- Closure is in the torus, allowing winding. The endpoint map is independent of the field. -/
structure Contour (N : Shape) where
  point : Site N
  word : List Dir
  closed : (links (1 : Field N)).endAt point word = point

namespace Contour

variable (C : Contour N)

theorem closes (U : Field N) : (links U).endAt C.point C.word = C.point := C.closed

def hol (U : Field N) := (links U).along C.point C.word

def value (U : Field N) : ℂ := (C.hol U).val.trace / 2

lemma equivariant (g : Frames N) (U : Field N) :
    C.hol (rotate g U) = g C.point * C.hol U * (g C.point)⁻¹ := by
  rw [hol,rotated_word,C.closes]
  rfl

theorem gauge (g : Frames N) (U : Field N) : C.value (rotate g U) = C.value U := by
  rw [value,C.equivariant]
  exact congrArg (· / 2) (conjugated_trace _ _)

theorem real (U : Field N) : star (C.value U) = C.value U := by
  rw [value,star_div₀,real_trace]
  simp

lemma half (U : Field N) : (C.value U).re = (C.hol U).val.trace.re / 2 := by
  simp [value,div_eq_mul_inv]

theorem bound (U : Field N) : ‖C.value U‖ ≤ 1 := by
  rw [value,norm_div,trace_fin_two]
  have e : ‖(2:ℂ)‖ = 2 := by simp
  rw [e,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  linarith only [entry_le (C.hol U).property 0 0,entry_le (C.hol U).property 1 1]

theorem continuous : Continuous C.value :=
  (along_continuous C.point C.word).subtype_val.matrix_trace.div_const _

lemma unit : C.value 1 = 1 := by
  simp [value,hol,along_identity]

end Contour

#print axioms Contour.closes
#print axioms Contour.equivariant
#print axioms Contour.gauge
#print axioms Contour.real
#print axioms Contour.half
#print axioms Contour.bound
#print axioms Contour.continuous
#print axioms Contour.unit

end YMCS.Torus.WilsonLoop
