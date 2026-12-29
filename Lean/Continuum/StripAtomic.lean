import StripCompact
/-! Atomic finite measures formed from any countable nonnegative array and any nonnegative intermediate energies. -/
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

def frozen (A : ℕ × ℕ → ℝ) (E : ℕ → ℝ) (s : ℝ) (i : ℕ × ℕ) :=
  A i * exp (-s*E i.2)

lemma frozen_series (a : ∀ i, 0 ≤ A i) (b : Summable A)
    (e : ∀ i, 0 ≤ E i) (p : 0 ≤ s) : Summable (frozen A E s) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (a i) (exp_pos _).le)
    (fun i => mul_le_of_le_one_right (a i) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) (e i.2)))) b

lemma heat_zero (ν : FiniteMeasure Heat) : heatMoment ν 0 = ν.mass := by
  unfold heatMoment
  simp only [Real.rpow_zero,integral_const,smul_eq_mul,mul_one,measureReal_def,
    ← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

theorem atomic (a : ∀ i, 0 ≤ A i) (b : Summable A) (e : ∀ i, 0 ≤ E i) :
    ∃ ν : FiniteMeasure Heat, ∀ s : ℝ, 0 ≤ s → HasSum (frozen A E s) (heatMoment ν s) := by
  let f (i : ℕ × ℕ) : Heat := ⟨exp (-E i.2),(exp_pos _).le,
    exp_le_one_iff.mpr (neg_nonpos.mpr (e _))⟩
  let w (i : ℕ × ℕ) := ENNReal.ofReal (A i)
  let ρ := Measure.sum (fun i => w i • Measure.dirac (f i))
  have h : IsFiniteMeasure ρ := by
    constructor
    simp only [ρ,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
    exact b.tsum_ofReal_lt_top
  refine ⟨⟨ρ,h⟩,fun s p => ?_⟩
  have g (i) : (f i : ℝ)^s = exp (-s*E i.2) := by
    dsimp only [f]
    rw [← exp_mul,show -E i.2*s = -s*E i.2 by ring]
  have q : Summable (fun i => (w i).toReal * ‖(f i : ℝ)^s‖) := by
    simp only [g,Real.norm_eq_abs,abs_of_pos (exp_pos _),w,ENNReal.toReal_ofReal (a _)]
    exact frozen_series a b e p
  have u := hasSum_integral_sum_dirac (x := f) (c := w) (f := fun y : Heat => (y:ℝ)^s)
    (fun _ => ENNReal.ofReal_ne_top) q
  simp only [smul_eq_mul,g,w,ENNReal.toReal_ofReal (a _)] at u
  exact u

end Strip

end Exterior
end YMCS.Five
end
