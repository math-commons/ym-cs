import JetMeanTail
import BoundMean
import BoundUnion

/-!
# Spatially priced tail for an inherited insertion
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


open YMCS.Curvature.Jet
variable [Countable J]

def meanBelow (b : Spare P) (i : Fin n) (N : ℕ) (u : J → ℂ) :=
  letI : LinearOrder (Free l M ⊕ Fin n) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  meanLow (alphabet s p A q G) P YMCS.Marked.Rows.right tag (factor s p q) b lowPart i N u

theorem mean_below (N : ℕ) (b : Spare P) (bound : TwoFields.Anchors s p ξ G)
    (t : Tuning s ξ P)
    (r : exp 8 * (∑ i, cost (toll s p (q i)) (A i)) ≤ 1) (i : Fin n) :
    ∃ X : AbsoluteComposition.Series J, cost (outgoing s p (q i)) X ≤
      (YMCS.Curvature.Jet.coefficient N / P.δ * P.t)^N ∧ ∀ u : J → ℂ, ∀ hu : ∀ j, ‖u j‖ ≤ 1,
      correction s P p A q G b i u = meanBelow s P p A q G b i N u +
        Evaluation.test (character u hu) X := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free l M ⊕ Fin n) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have old := TwoFields.joint_row s p G bound t
  have row := attach_row _ _ Prod.fst P b old (small s P p A q t.radius r)
  obtain ⟨X,a,y⟩ := mean_tail (alphabet s p A q G) P YMCS.Marked.Rows.right
    tag (factor s p q) b row (YMCS.Marked.Rows.support _ _ _)
    lowPart i N (rate_pos s).le (nn p q) (includes s p A q G)
    (span p q) (allowance s p q) (contains p q)
  refine ⟨X,(le_of_eq ?_).trans a,y⟩
  simp [cost,outgoing,SpatialCost.actual,SpatialCost.positions,RowSubstitution.w,location,
    YMCS.Marked.Rows.right]

#print axioms mean_below

end YMCS.Torus.Vacuum.Slice.BoundMarks
