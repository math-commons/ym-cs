import SignedFiveSampleMVT
/-! Bound the whole interval from a coarse derivative bound and a dense sample. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

open Set
variable {a l w ε x y : ℝ} {u₁ u₂ : ℝ → ℝ} {P : ℂ →L[ℝ] ℝ}

lemma sample_diff (t : ∀ z ∈ Icc a b, HasDerivAt u₁ (u₂ z) z)
    (v : ∀ z ∈ Icc a b, |u₂ z| ≤ K)
    (l : x ∈ Icc a b) (u : y ∈ Icc a b) (r : x ≤ y) :
    |u₁ y-u₁ x| ≤ K*(y-x) := by
  rcases r.eq_or_lt with h|h
  · simp [h]
  obtain ⟨z,e,g⟩ := mean_on t l.1 h u.2
  have d := v z e
  rw [g,abs_div,abs_of_pos (sub_pos.mpr h)] at d
  exact (div_le_iff₀ (sub_pos.mpr h)).mp d

lemma OftenSmall.bound (e : OftenSmall a b w ε u₁) (p : 0 < w) (h : a+w ≤ b)
    (t : ∀ z ∈ Icc a b, HasDerivAt u₁ (u₂ z) z)
    (v : ∀ z ∈ Icc a b, |u₂ z| ≤ K)
    (l : x ∈ Icc a b) : |u₁ x| ≤ ε+K*w := by
  obtain ⟨y,⟨i,j⟩,m₀⟩ := e (min x (b-w)) (le_min l.1 (by linarith))
    (by linarith [min_le_right x (b-w)])
  have b₀ : y ∈ Icc a b := ⟨le_trans (le_min l.1 (by linarith)) i,
    by linarith [min_le_right x (b-w)]⟩
  have a₀ : 0 ≤ K := (abs_nonneg _).trans (v x l)
  rcases le_total x y with r₀|r₀
  · have g := sample_diff t v l b₀ r₀
    have z := g.trans (mul_le_mul_of_nonneg_left
      (show y-x ≤ w by linarith [min_le_left x (b-w)]) a₀)
    rw [abs_sub_comm] at z
    linarith [abs_sub_abs_le_abs_sub (u₁ x) (u₁ y)]
  have f := (sample_diff t v b₀ l r₀).trans (mul_le_mul_of_nonneg_left
    (show x-y ≤ w by rcases min_choice x (b-w) with d|d <;> linarith [l.2]) a₀)
  linarith [abs_sub_abs_le_abs_sub (u₁ x) (u₁ y)]

end YMCS.Marked.Shell.LocalPhase
end
