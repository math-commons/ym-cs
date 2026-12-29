import CloverShellRotorChange
/-! The centered density obeys a linear weighted bound when adding one site that meets the test. -/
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

omit [IsProbabilityMeasure μ] in
lemma Tracks.raise (u : Tracks μ A w 0 W M) : Tracks μ A w d W M :=
  fun v b z _ => u v b z z

omit [IsProbabilityMeasure μ] in
lemma weighted_update (a : Integrable W μ) (t : Local T q g)
    (c : Weighted μ (A.erase i) w (w i) H K)
    (e : ∀ x, W₁ x = W x * (H x + 1)) (v : Integrable W₁ μ)
    (z : Z μ W ≠ 0) (z₁ : Z μ W₁ ≠ 0) (n : 0 ≤ M)
    (h : Tracks μ (A.erase i) w 0 (bias μ W g) M) (r : Reads μ A W₁ ‖Z μ W₁‖)
    (u : Local S p f) (b : ℝ) (y : 0 ≤ b) (l : ∀ j ∈ S, w j ≤ b) (j : i ∈ S ∩ A) :
    ‖∫ x, bias μ W₁ g x * f x ∂μ‖ ≤
      M * (1+3*K) * 2^(S ∩ A.erase i).card * p * b := by
  have o := l i (mem_inter.mp j).1
  have m : Tracks μ (A.erase i) w (w i) (bias μ W g * H) (M*K) := c.shift (bias_int a t) n h.raise
  have k : ‖Z μ W₁‖ * ‖readAt μ W₁ g - readAt μ W g‖ ≤ M*K*b := by
    rw [bias_delta a t c.price e v z z₁]
    simpa using m Local.one b y o (by simp)
  have d : (S ∩ A).card = (S ∩ A.erase i).card + 1 := by
    rw [show S ∩ A.erase i = (S ∩ A).erase i by ext; simp; tauto]
    exact (card_erase_add_one j).symm
  rw [bias_shift a t c.price e v u]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul]
  refine (add_le_add (add_le_add (m u b y o l) (h u b y y l))
    (mul_le_mul_of_nonneg_right (r u) (norm_nonneg _))).trans ?_
  have x := mul_le_mul_of_nonneg_right k (mul_nonneg
    (show (0:ℝ) ≤ 2^(S ∩ A.erase i).card by positivity) u.nn)
  rw [d,pow_succ]
  linarith only [x]

end YMCS.Marked.Patch
end
