import CloverShellTangentRelative
/-! Uniform comparison with the independent product measure for a complex interaction and an arbitrary measurable cylinder. -/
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

theorem Model.product (h : Model μ J K) (k : K ≤ 1/4) (A : Finset ι) (u : Local S p f) :
    ‖readAt μ (J A) f - ∫ y, f y ∂μ‖ ≤ 4*K * ((2^(S ∩ A).card - 1) * p) := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    by_cases d : Disjoint A S
    · obtain ⟨_,v⟩ := h.localAt A
      rw [readAt,apart h.independent v u d,disjoint_iff_inter_eq_empty.mp d.symm,card_empty,
        pow_zero,sub_self,zero_mul,mul_zero,← Z,mul_div_cancel_left₀ _ (h.live k _),sub_self,norm_zero]
    obtain ⟨i,x,y⟩ := not_disjoint_iff.mp d
    have r : (S ∩ A).card = (S ∩ A.erase i).card + 1 := by
      rw [show S ∩ A.erase i = (S ∩ A).erase i by ext; simp; tauto]
      exact (card_erase_add_one (mem_inter.mpr ⟨y,x⟩)).symm
    refine (norm_sub_le_norm_sub_add_norm_sub _ (readAt μ (J (A.erase i)) f) _).trans
      ((add_le_add (h.difference k x u) (ih _ (erase_ssubset x))).trans_eq ?_)
    rw [r,pow_succ]
    ring

end YMCS.Marked.Patch
end
