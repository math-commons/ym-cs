import CloverShellTangentEnvelope
/-! One deletion changes the normalized signed moment by a local amount with no global absolute partition ratio. -/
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

def readAt (μ : Measure (ι → E)) (W f : (ι → E) → ℂ) :=
  (∫ x, W x * f x ∂μ) / Z μ W

omit [LinearOrder ι] [IsProbabilityMeasure μ] in
lemma normalize (a : Z μ W ≠ 0) (f : (ι → E) → ℂ) :
    readAt μ W f * Z μ W = ∫ x, W x * f x ∂μ :=
  div_mul_cancel₀ _ a

variable [Zero E]

lemma Model.bound (h : Model μ J K) (k : K ≤ 1/4) (A : Finset ι) (u : Local S p f) :
    ‖readAt μ (J A) f‖ ≤ 2^(S ∩ A).card * p := by
  rw [readAt,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.live k _))]
  exact (h.read k _ u).trans_eq (by ring)

lemma Model.difference (h : Model μ J K) (k : K ≤ 1/4) (x : i ∈ A) (u : Local S p f) :
    ‖readAt μ (J A) f - readAt μ (J (A.erase i)) f‖ ≤ 4*K * (2^(S ∩ A.erase i).card * p) := by
  obtain ⟨H,c,e⟩ := h.step A i x
  obtain ⟨_,w⟩ := h.localAt (A.erase i)
  have n : Reads μ (A.erase i) (J (A.erase i)) ‖Z μ (J (A.erase i))‖ := h.read k _
  have a := insertion w.integrable n c e u
  have b := scalar_move w.integrable n c e
  have z := lower_change w.integrable n c e
  let L := 2^(S ∩ A.erase i).card * p
  have m : 0 ≤ L := mul_nonneg (by positivity) u.nn
  have l : ‖Z μ (J (A.erase i))‖ ≤ 2 * ‖Z μ (J A)‖ := by
    nlinarith only [z,mul_le_mul_of_nonneg_left k (norm_nonneg (Z μ (J (A.erase i)))),
      norm_nonneg (Z μ (J (A.erase i)))]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (h.live k A))
  rw [← norm_mul,sub_mul,normalize (h.live k A)]
  let G := J (A.erase i)
  have eq : readAt μ G f * Z μ (J A) = (∫ y, G y * f y ∂μ) +
      readAt μ G f * (Z μ (J A) - Z μ G) := by
    unfold G
    rw [mul_sub,normalize (h.live k _)]
    ring
  unfold G at eq
  rw [eq,← sub_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  refine (add_le_add a (mul_le_mul (h.bound k _ u) b (norm_nonneg _) m)).trans ?_
  have d := mul_le_mul_of_nonneg_right l (mul_nonneg c.nn m)
  unfold L at d
  linarith only [d]

end YMCS.Marked.Patch
end
