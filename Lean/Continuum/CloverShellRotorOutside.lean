import CloverShellRotorTransfer
/-! If a test misses the active set, its response is zero unless it meets the source directly. -/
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

variable [Zero E]

lemma Model.exterior (h : Model μ J K) (k : K ≤ 1/4) (t : Local T q g)
    (s : ∀ i ∈ T, 2*(2^T.card*q) ≤ L*w i) (u : Local S p f)
    (d : Disjoint A S) (b : ℝ) (y : 0 ≤ b) (v : ∀ j ∈ S, w j ≤ b) (n : 0 ≤ L) :
    ‖∫ x, bias μ (J A) g x * f x ∂μ‖ ≤ ‖Z μ (J A)‖*L * 2^(S ∩ A).card * p * b := by
  obtain ⟨_,a⟩ := h.localAt A
  have p₀ := u.nn
  by_cases r : Disjoint T S
  · obtain ⟨_,e⟩ := bias_local (μ := μ) a t
    rw [apart h.independent e u (disjoint_union_left.mpr ⟨d,r⟩),
      bias_zero a.integrable (h.live k _) t,zero_mul,norm_zero]
    positivity
  obtain ⟨i,z,j⟩ := not_disjoint_iff.mp r
  let C := readAt μ (J A) g
  have r₁ : ‖C‖ ≤ 2^(T ∩ A).card*q := h.bound k A t
  have r₂ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card (show T ∩ A ⊆ T from inter_subset_left))
  have r₃ := (s i z).trans (mul_le_mul_of_nonneg_left (v i j) n)
  have m := h.read k A (t.mul u)
  have d₀ := disjoint_iff_inter_eq_empty.mp d.symm
  rw [union_inter_distrib_right,d₀,union_empty] at m
  have m₁ := h.read k A u
  rw [d₀,card_empty,pow_zero,mul_one] at m₁ ⊢
  have e : (fun x => bias μ (J A) g x * f x) =
      fun x => (J A * (g*f)) x - (J A*f) x * C := by
    funext x
    simp only [Pi.mul_apply,bias,C]
    ring
  rw [e,integral_sub (integrable_right a.integrable (t.mul u).meas (t.mul u).bound)
    ((integrable_right a.integrable u.meas u.bound).mul_const C),integral_mul_const]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  refine (add_le_add m (mul_le_mul m₁ r₁ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) p₀))).trans ?_
  have o := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r₂ t.nn)
    zero_le_two).trans r₃
  linarith only [mul_le_mul_of_nonneg_left o (mul_nonneg (norm_nonneg (Z μ (J A))) p₀)]

end YMCS.Marked.Patch
end
