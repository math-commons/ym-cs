import UncutReflection
import CoverPatch
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}

/-- Local comparison at one integration of the folded high expectation
with the high expectation using independent triples on every sheet.
The root-normalized sums contain *no* incoming discrepancy. -/
structure PatchComparison (x y ε : ℝ) where
  n : ℕ
  low : Fin n → ℝ
  high : Fin n → ℝ
  patch : Fin n → ℝ
  cost : Fin n → ℝ
  base : x = ∑ i, low i
  cover : y = ∑ i, high i
  restrictBase : ∀ i, |low i - patch i| ≤ cost i
  restrictCover : ∀ i, |high i - patch i| ≤ cost i
  total : 2*(∑ i, cost i) ≤ ε

theorem PatchComparison.bound {x y ε : ℝ} (h : PatchComparison x y ε) :
    |x-y| ≤ ε := by
  have eq : x-y = ∑ i, (h.low i - h.high i) := by
    rw [sum_sub_distrib,← h.cover,← h.base]
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h.total)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [← sub_sub_sub_cancel_right _ _ (h.patch i),two_mul]
    exact (abs_sub _ _).trans (add_le_add (h.restrictBase i) (h.restrictCover i))

/-- Logarithms of positive integrals are nonexpanding in the
essential supremum distance between log integrands. -/
theorem log_integral_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (a : Integrable f μ) (b : Integrable g μ)
    (x : 0 < ∫ i, f i ∂μ) (y : 0 < ∫ i, g i ∂μ)
    (h : ∀ᵐ i ∂μ, 0 < f i ∧ 0 < g i ∧ log (f i) - log (g i) ≤ C) :
    log (∫ i, f i ∂μ) - log (∫ i, g i ∂μ) ≤ C := by
  have p : (∫ i, f i ∂μ) ≤ exp C * ∫ i, g i ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae a (b.const_mul _) ?_
    filter_upwards [h] with i w
    have u := exp_le_exp.mpr w.2.2
    rwa [exp_sub,exp_log w.1,exp_log w.2.1,div_le_iff₀ w.2.1] at u
  have q := log_le_log x p
  rw [log_mul (exp_pos _).ne' y.ne',log_exp] at q
  linarith only [q]

theorem log_integral_diff {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (a : Integrable f μ) (b : Integrable g μ)
    (x : 0 < ∫ i, f i ∂μ) (y : 0 < ∫ i, g i ∂μ)
    (h : ∀ᵐ i ∂μ, 0 < f i ∧ 0 < g i ∧ |log (f i) - log (g i)| ≤ C) :
    |log (∫ i, f i ∂μ) - log (∫ i, g i ∂μ)| ≤ C := by
  refine abs_sub_le_iff.mpr ⟨log_integral_le a b x y ?_,log_integral_le b a y x ?_⟩
  · filter_upwards [h] with i w
    exact ⟨w.1,w.2.1,(abs_sub_le_iff.mp w.2.2).1⟩
  · filter_upwards [h] with i w
    exact ⟨w.2.1,w.1,(abs_sub_le_iff.mp w.2.2).2⟩

end
end YMCS.Torus.Vacuum.Forest
