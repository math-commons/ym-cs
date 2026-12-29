import DualTerm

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

variable [LinearOrder (Free l M)] (b : Anchors s q C G) (a : Tuning s C P)
    (u : J → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)

include b in
theorem full_exponent (X : Modes l M) (hx : ∀ i, ‖X i‖ ≤ P.δ/P.t) :
    PatchLaw.exponent (input s q G) P univ (factors s q u) X =
    exponentAt G P.t (combined (atSource s P X) u) (joint_unit (atSource_small s P X hx a) hu) := by
  rw [← (exp_labels s q G b (joint_unit (atSource_small s P X hx a) hu) P.t).tsum_eq,
    PatchLaw.exponent]
  exact tsum_congr (fun d => by rw [if_pos (subset_univ _),actual_term s q G d X hx])

def integralAt (T : Finset (Free l M)) (μ : Measure Colour.Triple) :=
  ∫ X : Modes l M, Complex.exp
    (exponentAt G P.t (combined (atSource s P (OutputRow.keep P T X)) u)
      (joint_unit (atSource_small s P _ (OutputRow.kept P T X) a) hu))
    ∂Conditioned.product μ (P.δ/P.t)

include b in
theorem actual_eq (T : Finset (Free l M)) (μ : Measure Colour.Triple) :
    actual (input s q G) P μ T (factors s q u) = integralAt s G a u hu T μ := by
  apply integral_congr_ae
  refine Eventually.of_forall fun X => congrArg Complex.exp ?_
  rw [← full_exponent s q G b a u hu _ (OutputRow.kept P T X)]
  exact OutputRow.masked (input s q G) P (physical s q G) T _ _

end
end YMCS.Torus.Vacuum.Slice.TwoFields
