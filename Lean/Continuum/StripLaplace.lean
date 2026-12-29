import StripRoutes
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! The vacuum contribution is the zero-energy atom of the positive spectral measure. The representation is a construction input. -/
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
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {g : ℝ → ℝ} {m a : ℝ}

structure Laplace (ν : Measure ℝ) (g : ℝ → ℝ) : Prop where
  positive : ∀ᵐ x ∂ν, 0 ≤ x
  rep : ∀ s : ℝ, 0 ≤ s → g s = ∫ x, exp (-s*x) ∂ν

lemma exp_vanish (p : 0 < a) :
    Tendsto (fun s : ℝ => exp (-s*a)) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => -a*s) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr p)
  exact (Real.tendsto_exp_atBot.comp h).congr' (Eventually.of_forall fun x => by
    rw [Function.comp_apply]; congr 1; ring)

omit [IsFiniteMeasure ν] in
lemma Laplace.domination (w : Laplace ν g) (p : 0 ≤ s) :
    ∀ᵐ x ∂ν, ‖exp (-s*x)‖ ≤ (1:ℝ) := by
  filter_upwards [w.positive] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) hx)

lemma Laplace.finite (w : Laplace ν g) (p : 0 ≤ s) :
    Integrable (fun x => exp (-s*x)) ν :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (w.domination p)

omit [IsFiniteMeasure ν] in
lemma Laplace.total (w : Laplace ν g) : g 0 = ν.real Set.univ := by
  rw [w.rep 0 le_rfl]
  simp

theorem Laplace.vacuum (w : Laplace ν g) : Tendsto g atTop (𝓝 (ν.real {0})) := by
  have b : Tendsto (fun s : ℝ => ∫ x, exp (-s*x) ∂ν) atTop
      (𝓝 (∫ x, ({0} : Set ℝ).indicator (fun _ => (1:ℝ)) x ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1:ℝ))
    · exact .of_forall fun _ => by fun_prop
    · exact (eventually_ge_atTop 0).mono fun _ p => w.domination p
    · exact integrable_const _
    filter_upwards [w.positive] with x hx
    rcases hx.eq_or_lt with e|p
    · subst x; simp
    rw [Set.indicator_of_notMem (show x ∉ ({0} : Set ℝ) from p.ne')]
    exact exp_vanish p
  rw [integral_indicator_const _ (measurableSet_singleton (0:ℝ)),smul_eq_mul,mul_one] at b
  exact b.congr' ((eventually_ge_atTop 0).mono fun x p => (w.rep x p).symm)

end Strip

end Exterior
end YMCS.Five
end
