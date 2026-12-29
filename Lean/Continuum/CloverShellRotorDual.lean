import CloverShellRotorPair
/-! The weighted estimate for one insertion yields its dual for the other, with no support restriction. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}

open ProbabilityTheory
variable [IsProbabilityMeasure μ] {W₁ : (ι → E) → ℂ}

variable {J : Finset ι → (ι → E) → ℂ}

variable [Zero E] [Fintype ι] {v : ι → ℝ}

theorem Coupled.dual (h : Coupled μ J w K) (k : K ≤ 1/5)
    (y : ∀ i, 0 ≤ w i) (z : ∀ i, 1 ≤ v i * w i)
    (u : Weighted μ univ w d f p) (a : 0 ≤ d) :
    Tracks μ univ v 0 (bias μ (J univ) f) (‖Z μ (J univ)‖ * 2*p*d) := by
  intro T q g t b r _ e
  obtain ⟨_,j⟩ := h.model.localAt univ
  have o := t.nn
  let L := 2*(2^T.card*q)*b
  have l : 0 ≤ L := by unfold L; positivity
  have s : ∀ i ∈ T, 2*(2^T.card*q) ≤ L*w i := by
    intro i m
    unfold L
    rw [mul_assoc _ b]
    exact le_mul_of_one_le_right (by positivity)
      ((z i).trans (mul_le_mul_of_nonneg_right (e i m) (y i)))
  have m := u.shift (bias_int j.integrable t)
    (mul_nonneg (norm_nonneg _) l) (Tracks.raise (h.estimate k t s l univ)) Local.one d a le_rfl (by simp)
  rw [bias_exchange j.integrable u.price.localAll t,inter_univ]
  simp only [Pi.one_apply,mul_one,empty_inter,card_empty,pow_zero,Pi.mul_apply] at m
  exact m.trans_eq (by unfold L; ring)

theorem Coupled.cov (h : Coupled μ J w K) (k : K ≤ 1/5)
    (y : ∀ i, 0 ≤ w i) (z : ∀ i, 1 ≤ v i * w i)
    (u : Weighted μ univ w d f p) (a : 0 ≤ d)
    (t : Weighted μ univ v b g q) (r : 0 ≤ b) :
    ‖connected μ (J univ) f g‖ ≤ 2*p*q*d*b := by
  obtain ⟨_,j⟩ := h.model.localAt univ
  have n := u.price.nn
  have m := t.shift (M := ‖Z μ (J univ)‖ * 2*p*d) (bias_int j.integrable u.price.localAll) (by positivity)
    (Tracks.raise (h.dual k y z u a)) Local.one b r le_rfl (by simp)
  rw [connected_eq j.integrable u.price.localAll t.price.localAll,norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (h.model.live (by linarith) _))]
  simp only [Pi.one_apply,mul_one,empty_inter,card_empty,pow_zero,Pi.mul_apply] at m
  exact m.trans_eq (by ring)

end YMCS.Marked.Patch
end
