import CoreTruncate
set_option autoImplicit false
open Finset Filter
open scoped Topology Classical
namespace YMCS.FixedSeries
noncomputable section
open AbsoluteSeries AbsoluteComposition Ward
variable {X : Type*} [Fintype X] {F : Series X} {u : X → ℝ} {c K : ℝ}
variable {ι : Type*} {L : Filter ι}

def Tested (Z : ι → Series X) (L : Filter ι) :=
  ∀ m : X →₀ ℕ, m ≠ 0 → ∃ y, Tendsto (fun i => entry m (Z i)) L (𝓝 y)

variable {Z : ι → Series X}

lemma Tested.finite_sum (v : Tested Z L) (d : ℕ) (u : X → ℝ) :
    ∃ y, Tendsto (fun i => cut d (Z i) u - cut d (Z i) 0) L (𝓝 y) := by
  have t (m : X →₀ ℕ) :
      ∃ y, Tendsto (fun i => entry m (Z i) * (mon u m - mon 0 m)) L (𝓝 y) := by
    by_cases e : m = 0
    · subst m
      have h : mon u 0 = mon (0 : X → ℝ) 0 := by simp [mon,slots]; exact prod_eq_one (fun i e => by simp at e)
      simp only [h,sub_self,mul_zero]
      exact ⟨_,tendsto_const_nhds⟩
    obtain ⟨w,h⟩ := v m e
    exact ⟨_,h.mul_const _⟩
  choose a h using t
  simp_rw [centered_cut]
  exact ⟨∑ m ∈ finite X d, a m,tendsto_finsetSum _ (fun m _ => h m)⟩

lemma error (p : 0 ≤ c) (q : c ≤ 1) (h : ∀ i, |u i| ≤ c) (d : ℕ)
    (x : ‖F‖ ≤ K) :
    dist (Scalar.value F u - Scalar.value F 0) (cut d F u - cut d F 0) ≤ 2*K*c^d := by
  rw [dist_eq_norm,sub_sub_sub_comm]
  have a := truncation p q h d F
  have b := truncation p q (u := (0 : X → ℝ)) (fun i => by simp [p]) d F
  refine (norm_sub_le ..).trans ((add_le_add a b).trans ?_)
  rw [← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)

end
end YMCS.FixedSeries
