import FaceEvents
import RectNormalize
set_option autoImplicit false
open MeasureTheory Real Filter
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Comparison.Laws
noncomputable section
variable {M : Shape} {I J : Laws M} {t : ℝ}

def flatSet (M : Shape) (r : ℝ) := {U : Field M | Forest.flat r U}

lemma visible (M : Shape) (r : ℝ) : MeasurableSet (flatSet M r) := by
  change MeasurableSet {U : Field M | ∀ x i j, defect (face U x i j) ≤ r}
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => measurableSet_le
      (defect_continuous.comp (face_continuous x i j)).measurable measurable_const

def inner (J : Laws M) (r : ℝ) : Laws M :=
  ⟨(flatSet M r).indicator J.a,(flatSet M r).indicator J.e,(flatSet M r).indicator J.p,
    J.ia.indicator (visible M r),J.ie.indicator (visible M r),J.ip.indicator (visible M r)⟩

lemma inner_trace (J : Laws M) (r : ℝ) :
    (J.inner r).trace = ∫ U in flatSet M r, J.a U ∂prior M := integral_indicator (visible M r)

lemma inner_mass (J : Laws M) (r : ℝ) : (J.inner r).mass ≤ J.mass := by
  refine integral_mono (J.inner r).ia.norm J.ia.norm ?_
  intro x
  simp only [inner,Set.indicator]
  split <;> simp

lemma inner_diff (I J : Laws M) (r : ℝ) :
    (I.sub (J.inner r)).mass ≤ (I.sub J).mass + (Forest.exterior M r).variation J := by
  rw [mass,mass,Test.variation,
    ← integral_add (I.sub J).ia.norm ((Forest.exterior M r).weight J.ia.norm)]
  refine integral_mono (I.sub (J.inner r)).ia.norm
    ((I.sub J).ia.norm.add ((Forest.exterior M r).weight J.ia.norm)) ?_
  intro U
  by_cases h : Forest.flat r U
  · simp [sub,inner,Set.indicator,flatSet,Forest.exterior,Test.restrict,h]
  simp [sub,inner,Set.indicator,flatSet,h,Forest.exterior_one U h]
  simpa using norm_add_le (I.a U - J.a U) (J.a U)

end
end YMCS.Torus.Vacuum.Comparison.Laws
