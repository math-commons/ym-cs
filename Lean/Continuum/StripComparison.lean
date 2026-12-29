import StripAtomic
/-! Replacing the initial energy by zero costs a vanishing error at each fixed separation. -/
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

open MeasureTheory
open scoped NNReal ENNReal
variable {A : ℕ × ℕ → ℝ} {E : ℕ → ℝ}

variable {d : ℕ} {m B D V : ℝ}

lemma frozen_le (a : ∀ i, 0 ≤ A i) (e : ∀ i, 0 ≤ E i) (p : 0 ≤ s) (i : ℕ × ℕ) :
    frozen A E s i ≤ term A E s i := by
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (sub_le_self _ (e i.1)) (neg_nonpos.mpr p))) (a i)

lemma frozen_upper (a : ∀ i, 0 ≤ A i) (u : banded E d δ m) (p : 0 ≤ s)
    (i : ℕ × ℕ) : term A E s i ≤ frozen A E s i * exp (s*δ) + bad A E d s i := by
  rw [bad]
  split
  next =>
    exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (a _) (exp_pos _).le) (exp_pos _).le)
  next h =>
    rw [add_zero,term,frozen,mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (u.1 i.1 (lt_of_not_ge h))).2 p])) (a _)

theorem compare_series (a : ∀ i, 0 ≤ A i) (e : ∀ i, 0 ≤ E i)
    (u : banded E d δ m) (p : 0 ≤ s) (w : HasSum (frozen A E s) B)
    (h : HasSum (term A E s) D) (v : HasSum (bad A E d s) V) :
    B ≤ D ∧ D ≤ B * exp (s*δ) + V :=
  ⟨hasSum_le (frozen_le a e p) w h,hasSum_le (frozen_upper a u p) h
    ((w.mul_right _).add v)⟩

theorem compact_series (A : ℕ → ℕ × ℕ → ℝ) (E : ℕ → ℕ → ℝ)
    (a : ∀ᶠ n in atTop, ∀ i, 0 ≤ A n i) (e : ∀ᶠ n in atTop, ∀ i, 0 ≤ E n i)
    (u : ∀ᶠ n in atTop, Summable (A n)) (v : ∀ᶠ n in atTop, (∑' i, A n i) ≤ C) :
    ∃ (ν : FiniteMeasure Heat) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => ∑' i, frozen (A (φ n)) (E (φ n)) s i)
        atTop (𝓝 (heatMoment ν s)) := by
  classical
  let good (n : ℕ) := (∀ i, 0 ≤ A n i) ∧ Summable (A n) ∧ (∀ i, 0 ≤ E n i)
  have h (n : ℕ) : ∃ U : FiniteMeasure Heat, good n →
      ∀ s : ℝ, 0 ≤ s → HasSum (frozen (A n) (E n) s) (heatMoment U s) := by
    by_cases q : good n
    · obtain ⟨U,j⟩ := atomic q.1 q.2.1 q.2.2
      exact ⟨U,fun _ => j⟩
    exact ⟨0,fun j => (q j).elim⟩
  choose U i using h
  have g : ∀ᶠ n in atTop, good n := a.and (u.and e)
  have m : ∀ᶠ n in atTop, (U n).mass ≤ C.toNNReal := by
    filter_upwards [g,v] with n hn p
    have j := (i n hn 0 le_rfl).tsum_eq
    rw [show frozen (A n) (E n) 0 = A n by funext x; simp [frozen],heat_zero] at j
    rw [j] at p
    exact (NNReal.coe_le_coe.mp (p.trans (Real.le_coe_toNNReal C)))
  obtain ⟨ν,φ,b,l⟩ := heat_compact U _ m
  refine ⟨ν,φ,b,fun s p => (heat_continuity p l).congr' ?_⟩
  filter_upwards [b.tendsto_atTop.eventually g] with n hn
  exact (i _ hn s p).tsum_eq.symm

end Strip

end Exterior
end YMCS.Five
end
