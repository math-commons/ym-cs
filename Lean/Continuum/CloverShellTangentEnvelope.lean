import CloverShellTangentInduct
/-! Arbitrary independent product laws with sufficiently small complex interactions give estimates uniform in the untouched volume. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

open ProbabilityTheory
variable [IsProbabilityMeasure μ] {W₁ : (ι → E) → ℂ}

variable {J : Finset ι → (ι → E) → ℂ}

variable [Zero E]

theorem Model.read (h : Model μ J K) (k : K ≤ 1/4) (A : Finset ι) :
    Reads μ A (J A) ‖Z μ (J A)‖ := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    intro S p f u
    by_cases d : Disjoint A S
    · obtain ⟨M,t⟩ := h.localAt A
      rw [apart h.independent t u d,disjoint_iff_inter_eq_empty.mp d.symm,
        card_empty,pow_zero,mul_one,norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall u.bound)).trans
          (by simp)) (norm_nonneg _)
    obtain ⟨i,x,y⟩ := not_disjoint_iff.mp d
    obtain ⟨H,c,e⟩ := h.step A i x
    obtain ⟨_,w⟩ := h.localAt (A.erase i)
    exact reads_insert w.integrable (ih _ (erase_ssubset x)) c k e u (mem_inter.mpr ⟨y,x⟩)

theorem Model.live (h : Model μ J K) (k : K ≤ 1/4) (A : Finset ι) : Z μ (J A) ≠ 0 := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    rcases A.eq_empty_or_nonempty with e|⟨i,x⟩
    · simp [Z,e,h.empty]
    obtain ⟨H,c,e⟩ := h.step A i x
    obtain ⟨_,w⟩ := h.localAt (A.erase i)
    have y := lower_change w.integrable (h.read k _) c e
    exact norm_pos_iff.mp ((mul_pos (norm_pos_iff.mpr (ih _ (erase_ssubset x)))
      (by linarith : 0 < 1-K)).trans_le y)

end YMCS.Marked.Patch
end
