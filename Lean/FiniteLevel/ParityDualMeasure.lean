import ParityDualSplit
/-!
# Measurability of the rescaled mixed term under a high-mode law
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ray
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
open Slice.BoundMarks (Live)
open YMCS.Degrees YMCS.Occurrence
variable {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (ε : ℝ) (u : J → ℝ) (T : TwoFields.Mixed l M J) (X : Modes l M)

lemma coefficient_continuous (a : Live l M J) :
    Continuous (fun Y => coefficient s ε (atLow u) T Y a) := by
  unfold coefficient
  apply Continuous.mul _ continuous_const
  simp only [Occurrence.power,Finsupp.prod]
  apply continuous_finsetProd
  intro i _
  apply Continuous.pow
  cases i
  · simp only [TwoFields.combined,Sum.elim_inl,highArgument,Pi.smul_apply,smul_eq_mul]
    fun_prop
  exact continuous_const

theorem dual_measurable [Countable J] (hu : disk (atLow u)) {μ : Measure (Modes l M)}
    (hx : ∀ᵐ Y ∂μ, ∀ i, |highArgument (scaleHigh s) ε Y i| ≤ 1) {t : ℝ} (ht : |t| ≤ 1) :
    AEStronglyMeasurable (fun Y => dualSum s ε u T Y onlyOne t) μ := by
  let f := fun (I : Finset (Live l M J)) (Y : Modes l M) =>
    ∑ a ∈ I, dualTerm s ε u T Y onlyOne t a
  apply aestronglyMeasurable_of_tendsto_ae (f:=f) atTop
  · intro I
    apply Continuous.aestronglyMeasurable
    apply continuous_finsetSum
    intro a _
    unfold dualTerm
    split
    · exact continuous_const.mul (coefficient_continuous s ε u T a)
    exact continuous_const
  filter_upwards [hx] with Y y
  exact (Summable.of_norm_bounded ((absolute T).1.subtype _)
    (dual_bound s ε u T Y hu y onlyOne ht)).hasSum

#print axioms dual_measurable
end YMCS.Torus.WilsonLoop.Marked.Ray
end
