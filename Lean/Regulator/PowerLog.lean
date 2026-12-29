import TraceDeterminant

open Matrix Finset Filter
open scoped Matrix.Norms.Operator Classical Topology
noncomputable section
namespace YMCS.TraceSeries
variable {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) {C q R : ℝ}
    (p : 0 ≤ q) (powers : ∀ n : ℕ, ‖A^n‖ ≤ C*q^n)
    (r : 1 < R) (w : R*q < 1)

include powers r in
lemma disk_powers {z : ℂ} (h : z ∈ Metric.ball (0:ℂ) R) (n : ℕ) :
    ‖(z • A)^n‖ ≤ C*(R*q)^n := by
  rw [Metric.mem_ball,dist_zero_right] at h
  rw [smul_pow,norm_smul,norm_pow,mul_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h.le n) (powers n)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

include p powers r w in
lemma disk_diff {z : ℂ} (h : z ∈ Metric.ball (0:ℂ) R) :
    HasDerivAt (series A) (∑' n, slope A n z) z := by
  have rp : 0 < R := zero_lt_one.trans r
  have s := (summable_geometric_of_lt_one (mul_nonneg rp.le p) w).mul_left C
  refine hasDerivAt_tsum_of_isPreconnected ((s.mul_right ‖A‖).mul_left (Fintype.card I : ℝ))
    Metric.isOpen_ball (convex_ball (0:ℂ) R).isPreconnected (g := term A)
    (g' := slope A) (fun n y _ => slope_term A n y) ?_
    (Metric.mem_ball_self rp) (by simp [term]) h
  intro n y e
  exact (trace_bound _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (disk_powers A powers r e n)
      (norm_nonneg _))) (Nat.cast_nonneg _))

include p powers r w in
lemma disk_invariant {z : ℂ} (h : z ∈ Metric.ball (0:ℂ) R) :
    HasDerivAt (test A) 0 z := by
  have s := (summable_geometric_of_lt_one (mul_nonneg (zero_lt_one.trans r).le p) w).mul_left C
  have t : Summable (fun n : ℕ => (z • A)^n) :=
    s.of_norm_bounded (disk_powers A powers r h)
  let B := (∑' n : ℕ, (z • A)^n)*A
  have hb : (1-z • A)*B = A := by
    unfold B
    rw [← mul_assoc,t.one_sub_mul_tsum_pow,one_mul]
  have k := disk_diff A p powers r w h
  have c : Continuous (traceAddMonoidHom I ℂ) := continuous_id.matrix_trace
  have e : (∑' n, slope A n z) = B.trace :=
    ((t.hasSum.mul_right A).map (traceAddMonoidHom I ℂ) c).tsum_eq
  rw [e] at k
  have d := (determinant A z B hb).mul k.cexp
  rw [show (1-z • A).det * -B.trace * Complex.exp (series A z) +
    (1-z • A).det * (Complex.exp (series A z) * B.trace) = 0 by ring] at d
  exact d

include p powers in
theorem log_of_powers (e : q < 1) :
    Complex.exp (-∑' n : ℕ, coeff n • (A^(n+1)).trace) = (1-A).det := by
  have h : ∀ᶠ s : ℝ in 𝓝[>] 1, s*q < 1 :=
    mem_nhdsWithin_of_mem_nhds
      ((continuous_id.mul continuous_const).continuousAt.eventually
        (gt_mem_nhds (show (1:ℝ)*q < 1 by simpa)))
  obtain ⟨R,u,w⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin).and h).exists
  have r : 1 < R := u
  have t := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) R).isPreconnected (f := test A)
    (fun _ hz => (disk_invariant A p powers r w hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (disk_invariant A p powers r w hz).deriv)
    (x := 1) (y := 0) (by simpa [Metric.mem_ball])
    (Metric.mem_ball_self (zero_lt_one.trans r))
  simp [test,series,term] at t
  rw [Complex.exp_neg]
  exact (eq_inv_of_mul_eq_one_left t).symm

end YMCS.TraceSeries
end
