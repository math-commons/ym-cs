import LoopMultiplier
/-!
# Reversal, change of base point and the SU(2) product identity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

namespace Contour

variable (C D : Contour N)

def reverse : Contour N where
  point := C.point
  word := (links (1 : Field N)).backward C.word
  closed := by
    have h := ((links (1 : Field N)).reverse_along C.point C.word).2
    rwa [C.closed] at h

lemma hol_reverse (U : Field N) : C.reverse.hol U = (C.hol U)⁻¹ := by
  have h := ((links U).reverse_along C.point C.word).1
  rw [C.closes] at h
  exact h

theorem reversed (U : Field N) : C.reverse.value U = C.value U := by
  rw [value,C.hol_reverse,show ((C.hol U)⁻¹).val = (C.hol U).valᴴ from rfl,
    trace_conjTranspose,real_trace]
  rfl

lemma endpoint (U : Field N) (x : Site N) (p q : List Dir) :
    (links U).endAt x (p ++ q) = (links U).endAt ((links U).endAt x p) q := by
  simp [Links.endAt,add_assoc]

def chain (same : C.point = D.point) : Contour N where
  point := C.point
  word := C.word ++ D.word
  closed := by rw [endpoint,C.closed,same,D.closed]

lemma hol_chain (same : C.point = D.point) (U : Field N) :
    (C.chain D same).hol U = C.hol U * D.hol U := by
  change (links U).along C.point (C.word ++ D.word) = _
  rw [Links.join,C.closes]
  exact congrArg ((C.hol U) * ·) (congrArg (fun x => (links U).along x D.word) same)

def shift {p q : List Dir} (cut : C.word = p ++ q) : Contour N where
  point := (links (1 : Field N)).endAt C.point p
  word := q ++ p
  closed := by
    have h := C.closed
    rw [cut,endpoint] at h
    rw [endpoint,h]

theorem cyclic {p q : List Dir} (cut : C.word = p ++ q) (U : Field N) :
    (C.shift cut).value U = C.value U := by
  have h := C.closes U
  rw [cut,endpoint] at h
  change ((links U).along ((links U).endAt C.point p) (q ++ p)).val.trace / 2 =
    ((links U).along C.point C.word).val.trace / 2
  rw [cut,Links.join,Links.join,h]
  exact congrArg (· / 2) (trace_mul_comm _ _)

theorem product (same : C.point = D.point) (U : Field N) :
    2 * C.value U * D.value U =
    (C.chain D same).value U + (C.chain D.reverse same).value U := by
  have s := trace_scalar (D.hol U)
  rw [← Complex.coe_smul,Complex.conj_eq_iff_re.mp (real_trace _)] at s
  have a := congrArg (fun x : Block => ((C.hol U).val * x).trace) s
  simp only [Matrix.mul_add,trace_add,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul] at a
  simp only [value,hol_chain,hol_reverse]
  change 2 * ((C.hol U).val.trace / 2) * ((D.hol U).val.trace / 2) =
    ((C.hol U).val * (D.hol U).val).trace / 2 +
    ((C.hol U).val * ((D.hol U)⁻¹).val).trace / 2
  linear_combination -a/2

end Contour

#print axioms Contour.hol_reverse
#print axioms Contour.reversed
#print axioms Contour.endpoint
#print axioms Contour.hol_chain
#print axioms Contour.cyclic
#print axioms Contour.product

end YMCS.Torus.WilsonLoop
