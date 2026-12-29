import StripCutMixForm
import StripComparison
/-! Compactness for arbitrary nonnegative energies indexed by a pair of thermal states. -/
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
open MeasureTheory
open scoped NNReal ENNReal
variable {A : ℕ × ℕ → ℝ} {E : ℕ × ℕ → ℝ}

def clipped (A : ℕ × ℕ → ℝ) (E : ℕ × ℕ → ℝ) (s : ℝ) (i : ℕ × ℕ) :=
  A i * exp (-s*E i)

lemma clipped_series (a : ∀ i, 0 ≤ A i) (b : Summable A)
    (e : ∀ i, 0 ≤ E i) (p : 0 ≤ s) : Summable (clipped A E s) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (a i) (exp_pos _).le)
    (fun i => mul_le_of_le_one_right (a i) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) (e i)))) b

theorem pair_atomic (a : ∀ i, 0 ≤ A i) (b : Summable A) (e : ∀ i, 0 ≤ E i) :
    ∃ ν : FiniteMeasure Heat, ∀ s : ℝ, 0 ≤ s → HasSum (clipped A E s) (heatMoment ν s) := by
  let f (i : ℕ × ℕ) : Heat := ⟨exp (-E i),(exp_pos _).le,
    exp_le_one_iff.mpr (neg_nonpos.mpr (e _))⟩
  let w (i : ℕ × ℕ) := ENNReal.ofReal (A i)
  let ρ := Measure.sum (fun i => w i • Measure.dirac (f i))
  have h : IsFiniteMeasure ρ := by
    constructor
    simp only [ρ,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
    exact b.tsum_ofReal_lt_top
  refine ⟨⟨ρ,h⟩,fun s p => ?_⟩
  have g (i) : (f i : ℝ)^s = exp (-s*E i) := by
    dsimp only [f]
    rw [← exp_mul,show -E i*s = -s*E i by ring]
  have q : Summable (fun i => (w i).toReal * ‖(f i : ℝ)^s‖) := by
    simp only [g,Real.norm_eq_abs,abs_of_pos (exp_pos _),w,ENNReal.toReal_ofReal (a _)]
    exact clipped_series a b e p
  have u := hasSum_integral_sum_dirac (x := f) (c := w) (f := fun y : Heat => (y:ℝ)^s)
    (fun _ => ENNReal.ofReal_ne_top) q
  simp only [smul_eq_mul,g,w,ENNReal.toReal_ofReal (a _)] at u
  exact u

theorem pair_compact (A : ℕ → ℕ × ℕ → ℝ) (E : ℕ → ℕ × ℕ → ℝ)
    (a : ∀ᶠ n in atTop, ∀ i, 0 ≤ A n i) (e : ∀ᶠ n in atTop, ∀ i, 0 ≤ E n i)
    (u : ∀ᶠ n in atTop, Summable (A n)) (v : ∀ᶠ n in atTop, (∑' i, A n i) ≤ C) :
    ∃ (ν : FiniteMeasure Heat) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => ∑' i, clipped (A (φ n)) (E (φ n)) s i)
        atTop (𝓝 (heatMoment ν s)) := by
  classical
  let good (n : ℕ) := (∀ i, 0 ≤ A n i) ∧ Summable (A n) ∧ (∀ i, 0 ≤ E n i)
  have h (n : ℕ) : ∃ U : FiniteMeasure Heat, good n →
      ∀ s : ℝ, 0 ≤ s → HasSum (clipped (A n) (E n) s) (heatMoment U s) := by
    by_cases q : good n
    · obtain ⟨U,j⟩ := pair_atomic q.1 q.2.1 q.2.2
      exact ⟨U,fun _ => j⟩
    exact ⟨0,fun j => (q j).elim⟩
  choose U i using h
  have g : ∀ᶠ n in atTop, good n := a.and (u.and e)
  have m : ∀ᶠ n in atTop, (U n).mass ≤ C.toNNReal := by
    filter_upwards [g,v] with n hn p
    have j := (i n hn 0 le_rfl).tsum_eq
    rw [show clipped (A n) (E n) 0 = A n by funext x; simp [clipped],heat_zero] at j
    rw [j] at p
    exact (NNReal.coe_le_coe.mp (p.trans (Real.le_coe_toNNReal C)))
  obtain ⟨ν,φ,b,l⟩ := heat_compact U _ m
  refine ⟨ν,φ,b,fun s p => (heat_continuity p l).congr' ?_⟩
  filter_upwards [b.tendsto_atTop.eventually g] with n hn
  exact (i _ hn s p).tsum_eq.symm


end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
