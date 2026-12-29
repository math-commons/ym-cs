import BoundUnion

/-!
# A convergent background Taylor series for each correction
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.BoundMarks
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open YMCS.Degrees YMCS.Vertices YMCS.Occurrence
open YMCS.Marked.Rows
open MeasureTheory Real Metric
variable {l : ℕ+} {M : Shape} {n : ℕ} {m H σ : ℝ}
    (s : Scale l m H) (P : Parameters)
    {J : Type} (p : J → Point (fine l M) 1)
    (A : Fin n → A (TwoFields.Key l M J)) (q : Fin n → Site (fine l M))
open TwoFields (Key low combined whereAt joint_unit)

variable (G : TwoFields.Source l M J) {ξ : ℝ}
open YMCS.Marked.Rows

def correction (b : Spare P) (i : Fin n) (u : J → ℂ) :=
  LocalTag.moment (alphabet s p A q G) (twice P b) tag volume i
    (TaylorLog.decorate lowPart u (factor s p q))

def outgoing (x : Site (fine l M)) :=
  w (TwoFields.whereAt p) (rate_pos s).le {scaledSite l x}

variable [Countable J]

theorem output (b : Spare P) (bound : TwoFields.Anchors s p ξ G)
    (t : Tuning s ξ P)
    (r : exp 8 * (∑ i, cost (toll s p (q i)) (A i)) ≤ 1) (i : Fin n) :
    ∃ X : AbsoluteComposition.Series J, cost (outgoing s p (q i)) X ≤
      (1048576 * P.t / P.δ)^2 ∧ ∀ u : J → ℂ, ∀ hu : ∀ j, ‖u j‖ ≤ 1,
      Evaluation.test (character u hu) X = correction s P p A q G b i u := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free l M ⊕ Fin n) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have old := TwoFields.joint_row s p G bound t
  have row := attach_row _ _ Prod.fst P b old (small s P p A q t.radius r)
  obtain ⟨X,a,y⟩ := taylor_mean (alphabet s p A q G) (twice P b) YMCS.Marked.Rows.right
    tag (factor s p q) row (still_open _ b) (YMCS.Marked.Rows.support _ _ _)
    lowPart i (rate_pos s).le (nn p q) (includes s p A q G)
    (span p q) (allowance s p q) (contains p q)
  refine ⟨X,(le_of_eq ?_).trans (a.trans (uniform_disk _ b)),y⟩
  simp [cost,outgoing,SpatialCost.actual,SpatialCost.positions,RowSubstitution.w,location,
    YMCS.Marked.Rows.right]

#print axioms output

end YMCS.Torus.Vacuum.Slice.BoundMarks
