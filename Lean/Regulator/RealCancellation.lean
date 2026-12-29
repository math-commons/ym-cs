import RealLinear
namespace YMCS.PhysicalScalar
open MeasureTheory SourceMoment
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {G : Ω → ℝ}
  {A E B T : Ω → ℂ} {N q K J : ℝ}

/-- An inequality on the real integration support suffices. The
quadratic term and the finite-volume residual have different prices. -/
theorem cancel_real (p : 0 < q) (k : 0 ≤ K)
    (a : Control ν G A N q) (e : Control ν G E N q)
    (b : Control ν G B N q) (t : Control ν G T N q)
    (h : ∀ᵐ x ∂ν, |q * delta A E B x| ≤ K*(T x).re + J) :
    |Real.log ‖Z ν G A‖ - (Real.log ‖Z ν G E‖ + Real.log ‖Z ν G B‖)/2| ≤
      (2+K/2)*(N/q^2) + J/q := by
  have r := (le_abs_self (average ν G T).re).trans
    ((Complex.abs_re_le_norm _).trans t.first_le)
  have v := (real_linear a e b t h).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left r k) J)
  rw [abs_mul,abs_of_pos p] at v
  have y := (le_div_iff₀' p).mpr v
  rw [abs_le]
  rw [show (K*(N/(2*q))+J)/q = K/2*(N/q^2) + J/q by ring] at y
  constructor <;> linarith only [abs_le.mp y,abs_le.mp a.linear,
    abs_le.mp e.linear,abs_le.mp b.linear]

end
end YMCS.PhysicalScalar
