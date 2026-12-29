import PeakLatticeSine
/-!
# Real trace pairing identifies the normalized stability term
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
lemma color_trace (u v : Colour.Triple) :
    ⟪u,v⟫ = -(Colour.lie u * Colour.lie v).trace.re / 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [Colour.lie,algebra,trace_fin_two,Complex.mul_re,Complex.mul_im]
  ring

theorem skew_sign (b u v : Colour.Triple) :
    -⟪u,lieBracket b v⟫ = ⟪b,lieBracket u v⟫ := by
  rw [color_trace,color_trace,bracket_lie,bracket_lie,mul_sub,mul_sub,
    trace_sub,trace_sub]
  rw [trace_mul_comm (Colour.lie u) (Colour.lie b * Colour.lie v),
    trace_mul_comm (Colour.lie b) (Colour.lie u * Colour.lie v)]
  simp only [Matrix.mul_assoc,Complex.sub_re]
  ring

theorem color_error (u : Colour.Triple) (g : SU) :
    ‖Colour.adjoint g u - u - lieBracket (sine g) u‖ ≤
      2 * (op.d g 1)^2 * ‖u‖ := by
  rw [← lie_isometry,lie_sub,sine_commutator]
  exact second_order _ _

#print axioms color_trace
#print axioms skew_sign
#print axioms color_error

end YMCS.Peak.Lattice
