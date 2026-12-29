import StationaryTrace

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

open YMCS.AnalyticHistory YMCS.OutputRow YMCS.Ward YMCS.Ward.Link

variable [LinearOrder (Free l M)] (X : Family (fine l M)) (R : LiftRows l M J) (h : accepts s q R)
    (v : J → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1)
    (S : AnalyticHistory.Map (fine l M) M) (u : InputValue M) (a : Tuning s C P)
    (μ : Measure Colour.Triple)

def fullIntegral (F : Finset (Free l M)) :=
  ∫ Y : Modes l M,
    let z := atSource s P (OutputRow.keep P F Y)
    let hz := atSource_small s P _ (OutputRow.kept P F Y) a
    Complex.exp (exponentAt G P.t (combined z v) (joint_unit hz hv) +
      AnalyticHistory.total X (pull s q R h (point z v hz hv)))
    ∂Conditioned.product μ (P.δ/P.t)

/-- The old centered family in the physical integrand appears
exactly once, even at zero high field and for partial masks. -/
theorem full_identity (f : agreesAtZero R v hv S u) (F : Finset (Free l M)) :
    Complex.exp (oldAt S X u) * integralAt s (G+inserted X R) a v hv F μ =
      fullIntegral s q G X R h v hv a μ F := by
  rw [integralAt,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun Y => ?_
  have b := restore_integrand s q G X R h _ v
    (atSource_small s P _ (OutputRow.kept P F Y) a) hv S u P.t f
  exact (Complex.exp_add _ _).symm.trans (congrArg Complex.exp b)

end
end YMCS.Torus.Vacuum.Slice.TwoFields
