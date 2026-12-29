import CloverShellRotorOutside
/-! Weighted deletion for signed correlations at arbitrary volume. -/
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

structure Coupled (μ : Measure (ι → E)) (J : Finset ι → (ι → E) → ℂ)
    (w : ι → ℝ) (K : ℝ) : Prop where
  model : Model μ J K
  step : ∀ A, ∀ i ∈ A, ∃ H, Weighted μ (A.erase i) w (w i) H K ∧
    ∀ x, J A x = J (A.erase i) x * (H x + 1)

variable [Zero E]

theorem Coupled.estimate (h : Coupled μ J w K) (k : K ≤ 1/5) (t : Local T q g)
    (s : ∀ i ∈ T, 2*(2^T.card*q) ≤ L*w i) (n : 0 ≤ L) (A : Finset ι) :
    Tracks μ A w 0 (bias μ (J A) g) (‖Z μ (J A)‖*L) := by
  have z : K ≤ 1/4 := by linarith
  induction A using Finset.strongInductionOn  
  · rename_i A ih
    intro S p f u b y _ v
    by_cases d : Disjoint A S
    · exact h.model.exterior z t s u d b y v n
    obtain ⟨i,x,l⟩ := not_disjoint_iff.mp d
    obtain ⟨H,c,e⟩ := h.step A i x
    obtain ⟨_,a⟩ := h.model.localAt (A.erase i)
    obtain ⟨_,a₁⟩ := h.model.localAt A
    have r := lower_change a.integrable (h.model.read z _) c.price e
    have j : i ∈ S ∩ A := mem_inter.mpr ⟨l,x⟩
    have d₀ : (S ∩ A).card = (S ∩ A.erase i).card + 1 := by
      rw [show S ∩ A.erase i = (S ∩ A).erase i by ext; simp; tauto]
      exact (card_erase_add_one j).symm
    apply (weighted_update a.integrable t c e a₁.integrable (h.model.live z _)
      (h.model.live z _) (mul_nonneg (norm_nonneg _) n) (ih _ (erase_ssubset x))
      (h.model.read z A) u b y v j).trans
    have q₀ : ‖Z μ (J (A.erase i))‖ * (1+3*K) ≤ ‖Z μ (J A)‖ * 2 := by
      linarith only [r,mul_le_mul_of_nonneg_left k (norm_nonneg (Z μ (J (A.erase i))))]
    rw [d₀,pow_succ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right q₀ n] :
        ‖Z μ (J (A.erase i))‖*L*(1+3*K) ≤ ‖Z μ (J A)‖*L*2)
        (by positivity : (0:ℝ) ≤ 2^(S ∩ A.erase i).card)) u.nn) y).trans_eq (by ring)

end YMCS.Marked.Patch
end
