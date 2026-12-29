import InsertedValue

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

variable (D : Domain (fine l M)) (ρ : ℝ)
def transports (e f : Value (Key l M J)) :=
  ∃ v w, Related D ρ v w ∧
    (∀ i, evaluate e (R i) = (v i:ℂ)) ∧
    (∀ i, evaluate f (R i) = (w i:ℂ))

lemma pull_real (e : Value (Key l M J)) (x : RealAngles (fine l M)) (u : Scalar.fitsUnit x)
    (v : ∀ i, evaluate e (R i) = (x i:ℂ)) :
    AnalyticHistory.total X (pull s q R h e) = ∑ y, Scalar.value (X y) x := by
  refine sum_congr rfl (fun y _ => ?_)
  rw [← eval_inserted,← Scalar.read x (X y) u]
  refine AbsoluteComposition.eval (mark q) s.disk.data.pos.le Set.univ (locate ∘ tail)
    (X y) R (fun _ => Set.mem_univ _) h e _ ?_
  intro i
  rw [v,Scalar.realTest,Occurrence.point]

theorem same_old (a : Invariant D ρ X) (e f : Value (Key l M J)) (b : transports R D ρ e f) :
    AnalyticHistory.total X (pull s q R h e) = AnalyticHistory.total X (pull s q R h f) := by
  obtain ⟨u,w,t,i,j⟩ := b
  rw [pull_real s q X R h e u t.1 i,pull_real s q X R h f w t.2.1 j]
  exact sum_congr rfl (fun y _ => a _ _ t y)

include h in
theorem same_insert (a : Invariant D ρ X) (t : ℝ) (z' : Slot l M → ℝ) (v' : J → ℂ)
    (hz' : ∀ i, |z' i| ≤ 1) (hv' : ∀ i, ‖v' i‖ ≤ 1)
    (hi : transports R D ρ (point z v hz hv) (point z' v' hz' hv'))
    (lo : transports R D ρ (point 0 v (by simp) hv) (point 0 v' (by simp) hv')) :
    exponentAt (inserted X R) t (combined z v) (joint_unit hz hv) =
    exponentAt (inserted X R) t (combined z' v') (joint_unit hz' hv') := by
  rw [inserted_value s q X R h z v hz hv,inserted_value s q X R h z' v' hz' hv']
  exact congrArg₂ (· - ·) (same_old s q X R h D ρ a _ _ hi) (same_old s q X R h D ρ a _ _ lo)

end
end YMCS.Torus.Vacuum.Slice.TwoFields
