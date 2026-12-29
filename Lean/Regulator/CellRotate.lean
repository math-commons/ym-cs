import CellOrigin
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
open WilsonFree
variable {N M : Shape}

open Vacuum.Forest.Coupling Vacuum.Comparison Bridge.Chart
variable {β : ℝ} {K : ℤ} {j : ℕ}

def reindex (v : Site N) (p : Order) : Field N → Field (N ∘ p) :=
  axisMap p ∘ slide v

lemma measure_reindex (v : Site N) (p : Order) :
    MeasurePreserving (reindex v p) (prior N) (prior (N ∘ p)) :=
  (axis_law p).comp (slide_law v)

lemma gauge_reindex (v : Site N) (p : Order) (β : ℝ) (U : Field N) :
    gauge β (reindex v p U) = gauge β U := by
  refine tendsto_nhds_unique (polynomial_limit β _) ((polynomial_limit β U).congr ?_)
  intro j
  simp only [reindex,Function.comp_apply,polynomial_order,slide_poly]

lemma conjugate_level (k : ℤ) (z : ℂ) :
    (if -k < 0 then star (conj z) else conj z) ^ (-k).natAbs =
    (if k < 0 then star z else z) ^ k.natAbs := by
  rw [Int.natAbs_neg,Complex.star_def,starRingEnd_self_apply]
  rcases lt_trichotomy k 0 with a|rfl|a
  · rw [if_pos a,if_neg (by omega)]
  · simp
  rw [if_pos (by omega : -k < 0),if_neg (by omega)]

theorem density_reindex (v : Site N) (p : Order) (β : ℝ) (k : ℤ) :
    ∃ t : ℤ, ∀ U, density β t (reindex v p U) = density β k U := by
  obtain ⟨b,h⟩ := partner_order (N := N) p
  refine ⟨if b then -k else k,?_⟩
  intro U
  rw [density,density,gauge_reindex,← slide_det v k U]
  congr 1
  unfold determinant reindex
  rw [Function.comp_apply,h]
  cases b
  · rfl
  simp only [partner,if_true,det_conjTranspose]
  exact conjugate_level k _

end Rigid

end
end YMCS.Torus
