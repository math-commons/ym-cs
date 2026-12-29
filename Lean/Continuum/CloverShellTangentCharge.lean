import CloverShellTangentProduct
/-! A positive power of the shrinking width survives the conversion of row cost to uniform bounds on a growing product of balls. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

open YMCS.Vertices YMCS.CountableRows
variable {α : Type*} [Fintype ι] [NormedAddCommGroup E] [BorelSpace E]
    (V : Input ι α E ℂ) (P : Parameters)

def factor (P : Parameters) := P.δ/P.r * (P.δ/P.t)^2

lemma factor_pos : 0 < factor P := by
  have t := P.tp
  have d := t.trans_le P.td
  have r := P.rp
  unfold factor
  positivity

omit [BorelSpace E] [LinearOrder ι] [Fintype ι] in
lemma discounted (a : α) :
    P.t^V.p a * ‖V.coeff a‖ * (P.δ/P.t)^V.d a ≤ V.charge P a * factor P := by
  have t := P.tp
  have d := t.trans_le P.td
  have r := P.rp
  have z : P.δ ≤ P.r := by
    nlinarith only [(div_le_iff₀ r).mp P.ball,mul_le_mul_of_nonneg_right P.hc d.le,r]
  have b : 1 ≤ P.δ/P.t := (le_div_iff₀ t).mpr (by simpa using P.td)
  have x : P.δ^V.p a ≤ P.r^V.p a * (P.δ/P.r) := by
    have y := pow_le_of_le_one (div_nonneg d.le r.le) ((div_le_one r).mpr z) (Nat.ne_of_gt (V.pos a))
    rw [div_pow,div_le_iff₀ (by positivity)] at y
    rwa [mul_comm (P.r^_)]
  have j : V.d a ≤ V.p a + 2 := by rcases V.extra a with h|h <;> omega
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b j) (by positivity)).trans ?_
  rw [pow_add,← mul_assoc, mul_comm (P.t^_),mul_assoc ‖V.coeff a‖,← mul_pow,
    mul_div_cancel₀ _ t.ne']
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x (norm_nonneg _))
    (sq_nonneg _)).trans_eq (by unfold factor Input.charge; ring)

end YMCS.Marked.Patch
end
