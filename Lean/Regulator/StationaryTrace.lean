import InheritedStep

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
variable (X : Family (fine l M)) (R : LiftRows l M J)
    (h : accepts s q R) (z : Slot l M → ℝ) (v : J → ℂ)
    (hz : ∀ i, |z i| ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)

variable (S : AnalyticHistory.Map (fine l M) M) (u : InputValue M)

def agreesAtZero :=
  ∀ i, evaluate (point (0 : Slot l M → ℝ) v (by simp) hv) (R i) = evaluate u (S.rows i)

lemma old_read (a : agreesAtZero R v hv S u) :
    oldAt S X u = AnalyticHistory.total X (pull s q R h (point 0 v (by simp) hv)) := by
  let y := point (0 : Slot l M → ℝ) v (by simp) hv
  let g := pull s q R h y
  have e (i) : evaluate u (S.rows i) = g.atM (Finsupp.single i 1) :=
    (a i).symm.trans (eval_link s q R h y i)
  refine sum_congr rfl (fun i _ => ?_)
  have b := (Evaluation.test u).hasSum (exists_action S.rows S.bound (X i)).1.hasSum
  have c := (Evaluation.test g).hasSum (AbsoluteSeries.reconstruct (X i))
  exact b.unique (c.congr_fun fun m => reads (X i) S.rows u g e m)

include h in
theorem restore_integrand (t : ℝ) (a : agreesAtZero R v hv S u) :
    oldAt S X u + exponentAt (G + inserted X R) t (combined z v) (joint_unit hz hv) =
    exponentAt G t (combined z v) (joint_unit hz hv) +
      AnalyticHistory.total X (pull s q R h (point z v hz hv)) := by
  rw [exponent_add,inserted_value s q X R h z v hz hv,old_read s q X R h v hv S u a]
  abel

end
end YMCS.Torus.Vacuum.Slice.TwoFields
