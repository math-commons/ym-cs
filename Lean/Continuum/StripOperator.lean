import StripResult
import Mathlib.Analysis.InnerProductSpace.Orthonormal
/-! The column-square hypothesis follows from an operator norm bound. Orthonormality is needed only on the live states and padding is allowed. -/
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v : ℕ → H} {T : H →L[ℂ] H}

structure Frame (X : ℕ → ℝ) (v : ℕ → H) : Prop where
  orth : Orthonormal ℂ (fun i : ShortTrace.support X => v i.val)
  padded : ∀ i, X i ≤ 0 → v i = 0

def entries (v : ℕ → H) (T : H →L[ℂ] H) : MatrixEntries :=
  fun ij => inner ℂ (v ij.1) (T (v ij.2))

lemma Frame.short (a : Frame X v) (i : ℕ) : ‖v i‖ ≤ 1 := by
  rcases lt_or_ge 0 (X i) with p|p
  · exact (a.orth.norm_eq_one (⟨i,p⟩ : ShortTrace.support X)).le
  rw [a.padded i p,norm_zero]
  exact zero_le_one

lemma Frame.column_bound (a : Frame X v) (b : ‖T‖ ≤ C) (i : ℕ) :
    Summable (fun j => ‖entries v T (j,i)‖^2) ∧
    (∑' j, ‖entries v T (j,i)‖^2) ≤ C^2 := by
  have w : Function.support (fun j => ‖entries v T (j,i)‖^2) ⊆ ShortTrace.support X := by
    intro j hj
    by_contra n
    have e := a.padded j (le_of_not_gt n)
    exact hj (by simp [entries,e])
  have g := (hasSum_subtype_iff_of_support_subset w).mp
    (a.orth.inner_products_summable (T (v i))).hasSum
  have q := ((T.le_opNorm (v i)).trans (mul_le_of_le_one_right (norm_nonneg _) (a.short i))).trans b
  exact ⟨g.summable,g.tsum_eq.trans_le ((a.orth.tsum_inner_products_le _).trans
    (pow_le_pow_left₀ (norm_nonneg _) q 2))⟩

theorem Frame.bounded (a : Frame X v) (b : ‖T‖ ≤ C) : Bounded (entries v T) (C^2) :=
  ⟨fun i => (a.column_bound b i).1,fun i => (a.column_bound b i).2⟩

theorem operator_control {V : ℕ → ℕ → H} {Y : ℕ → ℕ → ℝ} {U : ℕ → H →L[ℂ] H}
    (a : ∀ᶠ n in atTop, Frame (Y n) (V n)) (b : ∀ᶠ n in atTop, ‖U n‖ ≤ C) :
    UniformColumns (fun n => entries (V n) (U n)) := by
  refine ⟨C^2,?_⟩
  filter_upwards [a,b] with n p q
  exact p.bounded q

end Strip

end Exterior
end YMCS.Five
end
