import StripCutMixFreeFixed
import StripCutMixDelay
/-! The two finite-volume endpoint masses are bounded by the same constant, independently of volume and temperature. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed

variable {P : MatrixEntries} {Q : ℕ → MatrixEntries}

lemma live_mix (h : ∀ i, Live X (Q i) 1) (D : Finset ℕ) (z : ℕ → ℂ) :
    Live X (mix D z Q) (cost D z) := by
  have l : flipEntry (mix D z Q) = mix D z (fun i => flipEntry (Q i)) := by
    funext i
    simp only [flipEntry,mix,Finset.sum_apply,Pi.smul_apply]
  refine ⟨⟨mix_bound D z (fun i => (h i).1.1),?_⟩,?_⟩
  · rw [l]
    exact mix_bound D z (fun i => (h i).1.2)
  rw [reduce_mix,show (fun i => reduce X (Q i)) = Q from funext fun i => (h i).2]

lemma start_mass (u : HeatList f X) (p : 0 < t) (m : 0 < μ) (h : Bounded P C) :
    Summable (entry P X μ 0 t) ∧ (∑' i, entry P X μ 0 t i) ≤ C := by
  have b : Summable (entry P X μ 0 t) := by
    convert pair_sum h u p m le_rfl p using 1
    funext i
    simp [pairTerms,term]
  refine ⟨b,?_⟩
  have w := b.hasSum.prod_fiberwise (fun i => (b.prod_factor i).hasSum)
  have e := (prob_one u p).mul_right C
  rw [one_mul] at e
  refine hasSum_le (fun i => ?_) w e
  simp only [entry,amplitude,mul_zero,zero_mul,exp_zero,mul_one,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (h.2 i) (prob_nn u p i)

lemma end_term (u : HeatList f X) (h : Live X P C) (μ : ℝ) (i : ℕ × ℕ) :
    pairTerms P X μ 0 t t i = entry (flipEntry P) X μ 0 t i.swap := by
  simp only [pairTerms,entry,term,amplitude,flipEntry,Prod.fst_swap,Prod.snd_swap,
    Prod.swap_prod_mk,mul_zero,zero_mul,exp_zero,mul_one]
  by_cases q : 0 < X i.2 ∧ 0 < X i.1
  · rw [prob_shift u q.1 μ,prob_shift u q.2 μ,
      mul_sub,exp_sub]
    field_simp
  have z : P (i.2,i.1) = 0 := (congrFun h.2 (i.2,i.1)).symm.trans (if_neg q)
  simp [z]

lemma end_mass (u : HeatList f X) (p : 0 < t) (m : 0 < μ) (h : Live X P C) :
    Summable (pairTerms P X μ 0 t t) ∧ (∑' i, pairTerms P X μ 0 t t i) ≤ C := by
  obtain ⟨v,y⟩ := start_mass u p m h.1.2
  have w : HasSum (pairTerms P X μ 0 t t) (∑' i, entry (flipEntry P) X μ 0 t i) := by
    rw [show pairTerms P X μ 0 t t = entry (flipEntry P) X μ 0 t ∘ (Equiv.prodComm ℕ ℕ)
      from funext (end_term u h μ)]
    exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr v.hasSum
  exact ⟨w.summable,w.tsum_eq.trans_le y⟩

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
