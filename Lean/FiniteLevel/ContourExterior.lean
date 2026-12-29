import ContourBall
/-!
# A fixed peak can be paid with the full conditional mass
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Real
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p c : ℝ}

theorem Replacement.exterior [SFinite μ] [IsProbabilityMeasure ν] {g f : X × Y → ℝ}
    (h : ∀ x, Replacement ν (fun y => g (x,y)) (fun y => f (x,y)) p c)
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hg : Integrable g (μ.prod ν))
    (pos : ∀ z, 0 ≤ g z) (hf : Integrable f (μ.prod ν)) :
    p*c * (∫ z, f z ∂μ.prod ν) ≤ ∫ z, g z ∂μ.prod ν := by
  rw [integral_prod _ hf,integral_prod _ hg,← integral_const_mul]
  apply integral_mono_ae (hf.integral_prod_left.const_mul _) hg.integral_prod_left
  filter_upwards [hg.prod_right_ae,hf.prod_right_ae] with x ig jf
  exact (h x).mass hp hc ig (fun y => pos (x,y)) jf

/-- Sum the estimates before removing the enlarged denominator. -/
theorem peaks {ι : Type*} [Fintype ι] {a : ι → X → ℝ} {f : X → ℝ} {M : ℝ}
    (ha : ∀ i, Integrable (a i) μ) (hf : Integrable f μ)
    (cover : ∀ x, f x ≤ ∑ i, a i x) (h : 0 < p*c)
    (bound : ∀ i, p*c * (∫ x, a i x ∂μ) ≤ M) :
    (∫ x, f x ∂μ) ≤ (Fintype.card ι : ℝ) / (p*c) * M := by
  refine (integral_mono hf (integrable_finsetSum _ (fun i _ => ha i)) cover).trans ?_
  rw [integral_finsetSum _ (fun i _ => ha i)]
  calc
    _ ≤ ∑ _i : ι, M/(p*c) := Finset.sum_le_sum (fun i _ =>
      (le_div_iff₀' h).mpr (bound i))
    _ = _ := by simp; ring

#print axioms Replacement.exterior
#print axioms peaks

end YMCS.Contour
