import StripCutEntries
/-! Absolute convergence and passage to the limit in the two-strip trace, with independently moving positive lengths. -/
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
variable {P : ℕ → MatrixEntries} {Q : MatrixEntries} {A : ℕ → ℕ → MatrixEntries} {D : ℕ → ℝ}

def pair (X : ℕ → ℝ) (P : MatrixEntries) (a b : ℝ) (i : ℕ × ℕ) :=
  X i.1 ^ a * X i.2 ^ b * ‖P (i.2,i.1)‖^2

def double (X : ℕ → ℝ) (P : MatrixEntries) (a b : ℝ) := ∑' i, pair X P a b i

lemma Data.double_price (d : Data f W) (e : ∀ᶠ i in atTop, Bounded (P i) C)
    (p : 0 < a) (q : 0 < b) (l : Tendsto u atTop (𝓝 a)) (r : Tendsto v atTop (𝓝 b)) :
    ∃ D : ℕ × ℕ → ℝ, Summable D ∧
      ∀ᶠ i in atTop, ∀ j, ‖pair (W i) (P i) (u i) (v i) j‖ ≤ D j := by
  obtain ⟨A,k,i,w⟩ := d.bound p l
  obtain ⟨B,h,j,z⟩ := d.bound q r
  refine ⟨_,(i.mul_of_nonneg j k h).mul_right C,?_⟩
  filter_upwards [e,w,z] with n m c y
  intro j
  rw [pair,norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (mul_le_mul (c _) (y _) (norm_nonneg _) (k _)) (entry_le m _)
    (sq_nonneg _) (mul_nonneg (k _) (h _))

theorem Data.double_limit (d : Data f W) (h : HeatList f X)
    (e : ∀ᶠ i in atTop, Bounded (P i) C) (z : Tendsto P atTop (𝓝 Q))
    (p : 0 < a) (q : 0 < b) (l : Tendsto u atTop (𝓝 a)) (r : Tendsto v atTop (𝓝 b)) :
    Summable (pair X Q a b) ∧ (∀ᶠ i in atTop, Summable (pair (W i) (P i) (u i) (v i))) ∧
    Tendsto (fun i => double (W i) (P i) (u i) (v i)) atTop (𝓝 (double X Q a b)) := by
  obtain ⟨D,s,w⟩ := d.double_price e p q l r
  have g := tendsto_pi_nhds.mp (d.ordered h)
  have i (j : ℕ × ℕ) : Tendsto (fun i => pair (W i) (P i) (u i) (v i) j) atTop
      (𝓝 (pair X Q a b j)) :=
    (((g j.1).rpow l (.inr p)).mul ((g j.2).rpow r (.inr q))).mul
      ((tendsto_pi_nhds.mp z (j.2,j.1)).norm.pow 2)
  exact ⟨Summable.of_norm_bounded s (fun j => le_of_tendsto (i j).norm (w.mono fun _ h => h j)),
    w.mono fun _ h => Summable.of_norm_bounded s h,tendsto_tsum_of_dominated_convergence s i w⟩

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
