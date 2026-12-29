import ShrinkCap
/-!
# Asymptotic signed cap replacement on refining even boxes of bounded physical volume
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

open LocalDet Near Vacuum.Forest
structure Refinement (W : ℕ → Shape) (β : ℕ → ℝ) : Prop where
  even : ∀ᶠ j in atTop, EvenBox (W j)
  grows : Tendsto β atTop atTop
  size : ∃ C, ∀ᶠ j in atTop, log (BulkFree.volume (W j)) ≤ C + 3*log (β j)

variable {W : ℕ → Shape} {β : ℕ → ℝ}

theorem Refinement.estimate (h : Refinement W β) (k : ℤ) :
    ∀ᶠ j in atTop, ‖capped (W j) (β j) k (penalty (β j)) / Z (W j) (β j) k - 1‖ ≤
      residue (accuracy (β j)) := by
  obtain ⟨D,p⟩ := prices (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,v⟩ := h.size
  filter_upwards [h.even,v,h.grows.eventually (eventually_gt_atTop 1),
    h.grows.eventually (eventually_ge_atTop ((k.natAbs:ℝ)*curvatureCost)),
    h.grows.eventually (sufficient k D C)] with j a b c d e
  exact criterion a p c.le (sub_nonneg.mpr d) (e _ b) (ramp_bad (threshold_pos c))

theorem Refinement.ratio (h : Refinement W β) (k : ℤ) :
    Tendsto (fun j => value (W j) (β j) k (penalty (β j))) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h.estimate k)
    (residue_zero.comp (accuracy_top.comp h.grows))

theorem Refinement.logs (h : Refinement W β) (k : ℤ) :
    Tendsto (fun j => logCapped (W j) (β j) k (penalty (β j)) -
      log (Z (W j) (β j) k).re) atTop (𝓝 0) :=
  approach_log h.grows (h.ratio k)

open scoped Matrix.Norms.L2Operator

theorem Refinement.inverse (h : Refinement W β) :
    ∀ᶠ j in atTop, ∀ U : Field (W j), admitted (threshold (β j)) U ≠ 0 →
      (dirac U).det ≠ 0 ∧ ‖(dirac U)⁻¹‖ ≤ Real.sqrt 2 := by
  filter_upwards [h.grows.eventually eventual_cap] with i v
  exact fun U t => ⟨(cap_unit (v _ U t)).ne_zero,inverse_norm (v _ U t)⟩

end SiteCut

#print axioms SiteCut.Refinement.estimate
#print axioms SiteCut.Refinement.ratio
#print axioms SiteCut.Refinement.logs
#print axioms SiteCut.Refinement.inverse

end FiveBox
end YMCS.Marked.FiniteLevel
