import LoopDistance
/-!
# Inserting a closed detour into any route, including a winding loop
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

namespace Contour

variable (A D : Contour N) {p q : List Dir}

def splice (h : A.word = p ++ q)
    (atD : (links (1 : Field N)).endAt A.point p = D.point) : Contour N where
  point := A.point
  word := p ++ D.word ++ q
  closed := by
    have t := A.closed
    rw [h,endpoint,atD] at t
    rw [endpoint,endpoint,atD,D.closed,t]

lemma splice_hol (h : A.word = p ++ q) (atD : (links (1 : Field N)).endAt A.point p = D.point)
    (U : Field N) :
    (A.splice D h atD).hol U =
      (links U).along A.point p * D.hol U * (links U).along D.point q := by
  have a : (links U).endAt A.point p = D.point := atD
  change (links U).along A.point (p ++ D.word ++ q) = _
  rw [Links.join,Links.join,endpoint,a,D.closes]
  rfl

theorem splice_bound (h : A.word = p ++ q)
    (atD : (links (1 : Field N)).endAt A.point p = D.point) (U : Field N) :
    ‖(A.splice D h atD).value U - A.value U‖^2 ≤ 2 * (1 - (D.value U).re) := by
  have a : (links U).endAt A.point p = D.point := atD
  have g : op.d ((A.splice D h atD).hol U) (A.hol U) = op.d (D.hol U) 1 := by
    rw [splice_hol,show A.hol U = (links U).along A.point A.word from rfl,h,Links.join,a]
    let u := (links U).along A.point p
    let v := (links U).along D.point q
    change op.d (u * D.hol U * v) (u * v) = _
    rw [op.right,← op.left u (D.hol U) 1,mul_one]
  have r : ‖((A.splice D h atD).hol U).val - (A.hol U).val‖ = ‖(D.hol U).val - 1‖ := g
  rw [D.half,← wilson_norm,← r]
  exact pow_le_pow_left₀ (norm_nonneg _) (half_trace_diff _ _) 2

end Contour

#print axioms Contour.splice_hol
#print axioms Contour.splice_bound

end YMCS.Torus.WilsonLoop
