import CloverShellTangentModel
/-! Pay for the full standardized radius cubed, with an inverse square root of the outgoing coupling. -/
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

def amplitude (P : Parameters) := P.t * (P.δ/P.t)^3 / P.u

lemma amplitude_bound : P.C * factor P ≤ amplitude P := by
  have p := P.tp
  have y := p.trans_le P.td
  have v := p.trans_le P.tu
  have r := P.rp
  have a : P.C * P.u / P.r ≤ 1 := P.tiny.trans (by norm_num)
  calc
    _ = P.C * P.u / P.r * amplitude P := by unfold factor amplitude; field_simp
    _ ≤ _ := mul_le_of_le_one_left (by unfold amplitude; positivity) a

open ProbabilityTheory
theorem model_at [Countable α] (h : Row V P) (a : amplitude P ≤ 1/8)
    (ind : iIndepFun (fun i (X : ι → E) => X i) μ) :
    Model μ (field V P) (2*amplitude P) := by
  have v := make V P h ((amplitude_bound P).trans (a.trans (by norm_num))) ind
  refine ⟨v.independent,v.empty,v.localAt,?_⟩
  intro A i t
  obtain ⟨g,k,e⟩ := v.step A i t
  exact ⟨g,k.mono (mul_le_mul_of_nonneg_left (amplitude_bound P) zero_le_two),e⟩

theorem signed_product [Countable α] [IsProbabilityMeasure μ] (h : Row V P)
    (a : amplitude P ≤ 1/8) (ind : iIndepFun (fun i (X : ι → E) => X i) μ) :
    Z μ (field V P univ) ≠ 0 ∧
    ∀ {S : Finset ι} {p : ℝ} {f : (ι → E) → ℂ}, Local S p f →
      ‖readAt μ (field V P univ) f - ∫ x, f x ∂μ‖ ≤ 8 * amplitude P * ((2^S.card-1)*p) := by
  have v := model_at V P h a ind
  have u : 2*amplitude P ≤ 1/4 := by linarith
  refine ⟨v.live u _,fun {S p f} t => ?_⟩
  simpa only [inter_univ,← mul_assoc,show (4:ℝ)*2 = 8 by norm_num] using v.product u univ t

end YMCS.Marked.Patch
end
