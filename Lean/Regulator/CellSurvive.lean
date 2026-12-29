import CellJointScan
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
open Prediction Cells Schur.Estimate LatticePaths
variable {M : Shape} {l : ℕ+} {s z : ℝ} {F : Field M → ℝ}
variable {X : Laws M} {f : Test M}

variable {g : Test M}

def oppositeTest (f : Test M) : Test M where
  w U := 1 - f.w U
  meas := measurable_const.sub f.meas
  lo U := sub_nonneg.mpr (f.hi U)
  hi U := sub_le_self _ (f.lo U)

def onFlat (r : ℝ) (f : Test M) : Test M :=
  f.restrict {U | flat r U} (by
    change MeasurableSet {U : Field M | ∀ x i j, defect (face U x i j) ≤ r}
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => measurableSet_le
        (defect_continuous.comp (face_continuous x i j)).measurable measurable_const)

lemma onFlat_le (r : ℝ) (f : Test M) (U : Field M) : (onFlat r f).w U ≤ f.w U := by
  simp only [onFlat,Test.restrict,Set.indicator,Set.mem_setOf_eq]
  split
  · exact le_rfl
  · exact f.lo U

lemma flat_sum (r : ℝ) (v : ∀ U, f.w U + g.w U = 1) (U : Field M) :
    (alert r f).w U + (onFlat r g).w U = 1 := by
  by_cases h : flat r U
  · simp only [alert,exterior,onFlat,Test.restrict,Set.indicator,Set.mem_setOf_eq,h,not_true_eq_false,
      if_false,if_true,max_eq_right (f.lo U),v U]
  · simp only [alert,exterior,onFlat,Test.restrict,Set.indicator,Set.mem_setOf_eq,h,not_false_eq_true,
      if_false,if_true,Test.sure,max_eq_left (f.hi U),add_zero]

lemma cut_sum (c : Cut l M) (p : 0 ≤ s) (v : ∀ U, f.w U + g.w U = 1) (U : Field (fine l M)) :
    (rejectOr c p f).w U + (Test.back c p g).w U = 1 := by
  have y : (Test.back c p f).w U + (Test.back c p g).w U =
      (Test.back c p (Test.sure M)).w U := by
    change (∫ V, Test.joint c f s U V ∂prior M) + (∫ V, Test.joint c g s U V ∂prior M) = _
    rw [← integral_add (Test.joint_int c f p U) (Test.joint_int c g p U)]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only [Test.joint,← mul_add,v V,Test.sure]
  rw [rejectOr,add_assoc,y,c.complement p]
  ring

lemma normalized_sum (a : Integrable F (prior M)) (h : 0 < z) (u : z = ∫ U, F U ∂prior M)
    (v : ∀ U, f.w U + g.w U = 1) :
    (∫ U, F U * f.w U ∂prior M) / z + (∫ U, F U * g.w U ∂prior M) / z = 1 := by
  rw [← add_div,← integral_add (f.weight a) (g.weight a),div_eq_iff h.ne',one_mul,u]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [← mul_add,v U,mul_one]

lemma chances_sum (h : X.positive) (v : ∀ U, f.w U + g.w U = 1) :
    chancesOf X f + chancesOf X g = both 1 :=
  Prod.ext (normalized_sum X.ie h.1 rfl v) (normalized_sum X.ip h.2 rfl v)
end
end YMCS.Torus.Vacuum.Forest
