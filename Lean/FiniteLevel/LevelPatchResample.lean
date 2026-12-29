import LevelPatchLaw
/-!
# Conditional resampling dominates each exceptional field without choosing competitors measurably
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}

open YMCS.Contour Slice Cells Forest
open SiteCut (Place mark mark_cont)
open scoped ENNReal
namespace Patch
variable {u c p w : ℝ} {L : Finset (Place N)}


theorem average (L : Finset (Place N)) {g : Field N → ℝ} (i : Integrable g (prior N)) :
    (∫ U, ∫ V, g (refresh L (U,V)) ∂prior N ∂prior N) = ∫ W, g W ∂prior N := by
  have h := invariant L
  have b := h.integrable_comp_of_integrable i
  have a : AEStronglyMeasurable g (Measure.map (refresh L) ((prior N).prod (prior N))) :=
    by rw [h.map_eq];exact i.aestronglyMeasurable
  have e := integral_map h.measurable.aemeasurable a
  rw [h.map_eq] at e
  exact (integral_prod _ b).symm.trans e.symm

theorem replace {g f : Field N → ℝ} (a : Integrable g (prior N)) (b : Integrable f (prior N))
    (z : ∀ W, 0 ≤ g W)
    (h : ∀ U, 0 < f U → ∃ B : Set (Field N), MeasurableSet B ∧ p ≤ (prior N).real B ∧
      ∀ V ∈ B, c * f U ≤ g (refresh L (U,V)))
    (hp : 0 ≤ p) (hc : 0 ≤ c) :
    p*c*(∫ U, f U ∂prior N) ≤ ∫ U, g U ∂prior N := by
  have i := (invariant L).integrable_comp_of_integrable a
  rw [← average L a,← integral_const_mul]
  refine integral_mono_ae (b.const_mul _) i.integral_prod_left ?_
  filter_upwards [i.prod_right_ae] with U j
  by_cases e : 0 < f U
  · obtain ⟨B,m,r,q⟩ := h U e
    rw [mul_assoc]
    exact ball_lower j (fun _ => z _) m r (mul_nonneg hc e.le) q
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hc) (not_lt.mp e)).trans
    (integral_nonneg fun _ => z _)

end Patch

#print axioms Patch.average
#print axioms Patch.replace

end YMCS.Level
