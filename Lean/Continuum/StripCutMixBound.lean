import StripCutMixForm
/-! Uniform column control for each finite complex linear combination. The bound is independent of both cutoff labels and of the volume. -/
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
open scoped ComplexConjugate Classical
variable {k : ℤ} {D : Finset ℕ} {z₁ z₂ : ℕ → ℂ} {P Q : MatrixEntries} {Z : ℕ → ℕ → ℂ}

def cost (D : Finset ℕ) (z : ℕ → ℂ) := (D.card:ℝ) * ∑ i ∈ D, ‖z i‖^2

lemma mix_single (D : Finset ℕ) (z : ℕ → ℂ) (P : ℕ → MatrixEntries) (b c : ℕ) :
    ‖mix D z P (c,b)‖^2 ≤
      (∑ i ∈ D, ‖z i‖^2) * ∑ i ∈ D, ‖P i (c,b)‖^2 := by
  simp only [mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have h := norm_sum_le D (fun i => z i * P i (c,b))
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq D (fun i => ‖z i‖) (fun i => ‖P i (c,b)‖))

lemma mix_bound (D : Finset ℕ) (z : ℕ → ℂ) {P : ℕ → MatrixEntries}
    (p : ∀ i, Bounded (P i) 1) : Bounded (mix D z P) (cost D z) := by
  have u (b : ℕ) (E : Finset ℕ) : ∑ c ∈ E, ‖mix D z P (c,b)‖^2 ≤ cost D z := by
    refine (sum_le_sum (fun c _ => mix_single D z P b c)).trans ?_
    rw [← mul_sum,sum_comm,cost,mul_comm (D.card:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    have w (i : ℕ) : ∑ c ∈ E, ‖P i (c,b)‖^2 ≤ 1 :=
      (((p i).1 b).sum_le_tsum E (fun _ _ => sq_nonneg _)).trans ((p i).2 b)
    simpa using sum_le_sum (s := D) (fun i _ => w i)
  exact ⟨fun b => summable_of_sum_le (fun _ => sq_nonneg _) (u b),
    fun b => Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (u b)⟩

lemma mix_limit (D : Finset ℕ) (z : ℕ → ℂ) {P : ℕ → ℕ → MatrixEntries}
    {Q : ℕ → MatrixEntries} (h : ∀ j, Tendsto (P j) atTop (𝓝 (Q j))) :
    Tendsto (fun i => mix D z (fun j => P j i)) atTop (𝓝 (mix D z Q)) :=
  tendsto_finsetSum _ fun j _ => (h j).const_smul _

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
