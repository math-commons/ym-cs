import StripCutWordOSDiagonal
/-! The exponentially weighted orbit of each centered finite sum is bounded. The bound may initially depend on the presentation. -/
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
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A : Law}
variable {m : ℝ} {V : Mixed.Table}

def weight (m : ℝ) (f : Space A) (s : ℝ≥0) := exp ((s:ℝ)*m) * ‖T s f‖

lemma weight_iff (f : Space A) (s : ℝ≥0) :
    weight m f s ≤ C ↔ ‖T s f‖ ≤ exp (-(s:ℝ)*m) * C := by
  rw [weight,neg_mul,exp_neg,le_inv_mul_iff₀ (exp_pos _)]

lemma weight_sum (f g : Space A) (s : ℝ≥0) :
    weight m (center (f+g)) s ≤ weight m (center f) s + weight m (center g) s := by
  have e : center (f+g) = center f + center g := by unfold center; rw [map_add]; abel
  rw [e,weight,weight,weight,← mul_add,map_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le

lemma weight_scalar (b : ℂ) (f : Space A) (s : ℝ≥0) :
    weight m (center (b • f)) s = ‖b‖ * weight m (center f) s := by
  simp only [weight,center,map_smul,← smul_sub,norm_smul]
  exact mul_left_comm _ _ _

lemma weight_bounded (q : Spectral A.data (2*m)) (f : Pre A) :
    ∃ C, ∀ s, weight m (center (f : Space A)) s ≤ C := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp [UniformSpace.Completion.coe_zero,weight,center]⟩
  | add f g hf hg =>
    obtain ⟨b,hb⟩ := hf
    obtain ⟨c,hc⟩ := hg
    rw [UniformSpace.Completion.coe_add]
    exact ⟨b+c,fun s => (weight_sum _ _ s).trans (add_le_add (hb s) (hc s))⟩
  | single x a =>
    rw [← Finsupp.smul_single_one x a,UniformSpace.Completion.coe_smul]
    refine ⟨‖a‖ * ‖center (state x)‖,fun s => ?_⟩
    rw [weight_scalar]
    exact mul_le_mul_of_nonneg_left ((weight_iff _ _).mpr (generator_decay q x s)) (norm_nonneg _)

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
