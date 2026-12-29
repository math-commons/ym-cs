import TraceDisk

open Matrix Finset Filter
open scoped Matrix.Norms.Operator Classical
noncomputable section
namespace YMCS.TraceSeries
variable {I : Type*} [Fintype I] [DecidableEq I]

variable [Nonempty I] (A : Matrix I I ℂ)

omit [Nonempty I] in
lemma resolvent (h : ‖A‖ ≤ 1/4) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 2) :
    ∃ B, (1 - z • A) * B = A ∧ (∑' n, slope A n z) = B.trace := by
  have t := summable_geometric_of_norm_lt_one
    (lt_of_le_of_lt (half A h hz) (by norm_num))
  refine ⟨(∑' n : ℕ, (z • A)^n)*A,?_,?_⟩
  · rw [← mul_assoc]
    exact (congrArg (· * A) t.one_sub_mul_tsum_pow).trans (one_mul A)
  · have c : Continuous (traceAddMonoidHom I ℂ) := continuous_id.matrix_trace
    exact ((t.hasSum.mul_right A).map (traceAddMonoidHom I ℂ) c).tsum_eq

def test (A : Matrix I I ℂ) (z : ℂ) := (1 - z • A).det * Complex.exp (series A z)

lemma invariant (h : ‖A‖ ≤ 1/4) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 2) :
    HasDerivAt (test A) 0 z := by
  obtain ⟨B,hB,e⟩ := resolvent A h hz
  have k := diff A h hz
  rw [e] at k
  have p := (determinant A z B hB).mul k.cexp
  rw [show (1-z • A).det * -B.trace * Complex.exp (series A z) +
    (1-z • A).det * (Complex.exp (series A z) * B.trace) = 0 by ring] at p
  exact p

theorem log_series (h : ‖A‖ ≤ 1/4) :
    Complex.exp (-∑' n : ℕ, coeff n • (A^(n+1)).trace) = (1-A).det := by
  have t := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) 2).isPreconnected (f := test A)
    (fun z hz => (invariant A h hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (invariant A h hz).deriv)
    (x := 1) (y := 0) (by norm_num [Metric.mem_ball]) (by norm_num [Metric.mem_ball])
  simp [test,series,term] at t
  rw [Complex.exp_neg]
  exact (eq_inv_of_mul_eq_one_left t).symm

end YMCS.TraceSeries
end
