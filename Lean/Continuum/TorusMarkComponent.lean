import TorusMarkStencil
/-! All six clover entries as differences of bounded real Wilson loop functions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}


open Matrix

lemma sum_contraction (A B : Corners → SU) :
    ((∑ i, leafSine (A i)) * (∑ i, leafSine (B i))).trace =
      -128 * (component A B : ℂ) := by
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,sine_trace,
    ← Finset.mul_sum,← Complex.ofReal_sum]
  rw [sum_comm,joined]
  push_cast
  ring

theorem component_eq (β : ℝ) (U : Field N) (x : Site N) (p : Label) :
    Y β U x p =
      (β:ℂ) * (component (blades U x p.1.1) (blades U x p.1.2) : ℂ) := by
  rw [Y,sum_sine,sum_sine,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    sum_contraction,smul_eq_mul,smul_eq_mul]
  field_simp
  ring_nf
  simp [Complex.I_sq]

lemma residual_nonneg (A B : Corners → SU) : 0 ≤ residual A B := by
  have g (X : Corners → SU) : 0 ≤ plaquettes X :=
    div_nonneg (sum_nonneg fun _ _ => (loss_range _).1) (by norm_num)
  exact add_nonneg (mul_nonneg (g _) (g _)) (div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (loss_range _).1) (by norm_num))

end YMCS.Marked.Stencil
end
