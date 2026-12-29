import CloverShellTangentVertex
/-! Summing precisely the interactions lost under deletion of one high position preserves the width gain. -/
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

def incident (A : Finset ι) (i : ι) (a : α) (X : ι → E) :=
  if V.S a ⊆ A ∧ i ∈ V.S a then V.term P X a else 0

lemma incident_price (h : Row V P) (A : Finset ι) (i : ι) (a : α) :
    Price μ (A.erase i) (incident V P A i a) (touch V P A i a * factor P) := by
  unfold incident touch
  split
  · refine ((vertex_local V P h a).price μ _).mono ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (factor_pos P).le
    apply mul_le_mul_of_nonneg_right _ (V.charge_nn P a)
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4)
      _).trans (Input.card_weight _).2
  simpa using Price.scalar μ (A.erase i) 0 le_rfl

lemma incident_sum [Countable α] (h : Row V P) (A : Finset ι) (i : ι) :
    Price μ (A.erase i) (fun X => ∑' a, incident V P A i a X) (P.C * factor P) := by
  obtain ⟨u,t⟩ := touch_bound V P h A i
  exact (Price.sum (u.hasSum.mul_right _) (incident_price V P h A i)).mono
    (mul_le_mul_of_nonneg_right t (factor_pos P).le)

end YMCS.Marked.Patch
end
