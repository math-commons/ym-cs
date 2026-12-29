import EvenBareCompareMass
/-!
# Uniform prices for every even level up to a fixed fraction of beta
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut

open Torus MeasureTheory Filter Real
open scoped Topology ComplexOrder
variable {N : Shape}

open LocalDet Vacuum.Forest
namespace Positive
variable {β t r D : ℝ} {k : ℤ} {a : ℝ → ℝ}


def coefficient := 8*log 26 + 4*log 2

lemma coefficient_pos : 0 < coefficient :=
  add_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

theorem affine (C L : ℝ) (h : 0 < r) :
    ∀ᶠ β : ℝ in atTop, C + L*log β ≤ β*r := by
  have t : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have b : Tendsto (fun x : ℝ => C / x + L * (log x / x)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (a := C) tendsto_id).add (t.const_mul L)
  filter_upwards [b.eventually (gt_mem_nhds h),eventually_gt_atTop (0:ℝ)] with β v z
  rw [← mul_div_assoc,← add_div,(div_lt_iff₀ z),mul_comm r] at v
  exact v.le

theorem budget (hr : 0 < r) (D : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ q : ℕ, (q:ℝ) ≤ (r/(8*coefficient))*β →
      overhead q + Mirror.bill q D β ≤ β*r/4 := by
  filter_upwards [affine (3+3*D+9*log 240) (9/2) (show 0 < r/8 by positivity)] with β h
  intro q x
  rw [div_mul_eq_mul_div] at x
  have u := (le_div_iff₀ (mul_pos (by norm_num) coefficient_pos)).mp x
  simp only [overhead,Mirror.bill,Mirror.constant,Int.natAbs_natCast]
  unfold coefficient at u
  linarith only [u,h]

theorem space {C : ℝ} (hc : 0 < C) (hr : 0 < r) :
    ∀ᶠ β : ℝ in atTop, 2*C*β^3 ≤ exp (β*r/4) := by
  filter_upwards [affine (log (2*C)) 3 (show 0 < r/4 by positivity),
    eventually_gt_atTop (0:ℝ)] with β h b
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith only [h]

end Positive

#print axioms Positive.coefficient_pos
#print axioms Positive.affine
#print axioms Positive.budget
#print axioms Positive.space

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
