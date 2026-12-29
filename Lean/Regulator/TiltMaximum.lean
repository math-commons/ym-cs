import TiltHalfDisk
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

variable {f : ℂ → ℂ} {a b : ℝ}

def weight (s : ℝ) (z : ℂ) := Complex.exp (-(s:ℂ)*barrier z)

lemma weight_norm (s : ℝ) (z : ℂ) :
    ‖weight s z‖ = Real.exp (-s*(barrier z).re) := by
  rw [weight,Complex.norm_exp]
  simp [Complex.mul_re]

lemma edge_price (order : a ≤ b) (real : ∀ x : ℝ, |x| ≤ 4 → ‖f x‖ ≤ Real.exp a)
    (disk : ∀ z, ‖z‖ ≤ 4 → ‖f z‖ ≤ Real.exp b)
    (z : ℂ) (h : z ∈ frontier upper) :
    ‖f z * weight (b-a) z‖ ≤ Real.exp a := by
  have u := frontier_subset_closure h
  rw [closed.closure_eq] at u
  have q := u.2
  rw [norm_mul,weight_norm]
  rcases edge h with r|r
  · have e : (z.re:ℂ) = z := Complex.ext rfl (by simpa using r.symm)
    have v := real z.re ((Complex.abs_re_le_norm z).trans q)
    rw [e] at v
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans v
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (flat r))
  · refine (mul_le_mul_of_nonneg_right (disk z q) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (arc u.1 r) (sub_nonneg.mpr order)]

/-- Propagate smallness on the real tilts to the signed packet. No
loss of an integration radius. Only the one-step tilt parameter varies. -/
theorem at_I (analytic : DifferentiableOn ℂ f (closedBall 0 4))
    (order : a ≤ b) (real : ∀ x : ℝ, |x| ≤ 4 → ‖f x‖ ≤ Real.exp a)
    (disk : ∀ z, ‖z‖ ≤ 4 → ‖f z‖ ≤ Real.exp b) :
    ‖f I‖ ≤ Real.exp ((a+b)/2) := by
  have d : DiffContOnCl ℂ (fun z => f z * weight (b-a) z) upper := by
    apply DifferentiableOn.diffContOnCl
    rw [closed.closure_eq]
    apply (analytic.mono (fun z h => mem_closedBall_zero_iff.mpr h.2)).mul
    unfold weight barrier
    fun_prop
  have hi : I ∈ upper := ⟨by simp,by simp⟩
  have r := norm_le_of_forall_mem_frontier_norm_le bounded d
    (edge_price order real disk) (subset_closure hi)
  rw [norm_mul,weight_norm,middle] at r
  rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub] at r
  rw [show (a+b)/2=a-(-(b-a)*(1/2)) by ring]
  exact r

end TiltDisk
end YMCS.SignedCover
end
