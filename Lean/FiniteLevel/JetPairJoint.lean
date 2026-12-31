import LocalJetJoint
import JetPairSeries
/-!
# Tail of the joint background and high alphabet for the two insertions
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.BoundMarks

open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open YMCS.Degrees YMCS.Vertices YMCS.Occurrence
open YMCS.Marked.Rows
open MeasureTheory Real Metric
variable {l : ℕ+} {M : Shape} {m H σ : ℝ}
    (s : Scale l m H) (P : Parameters)
    {J : Type} (p : J → Point (fine l M) 1)
    (A : Fin 2 → A (TwoFields.Key l M J)) (q : Fin 2 → Site (fine l M))
open TwoFields (Key low combined whereAt joint_unit)

variable (G : TwoFields.Source l M J) {ξ : ℝ}
open YMCS.Marked.Rows

open YMCS.Curvature.Jet

variable [Countable J]

def pairBelow (b : Spare P) (N : ℕ) (u : J → ℂ) :=
  letI : LinearOrder (Free l M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  pairLow (alphabet s p A q G) P YMCS.Marked.Rows.right tag (factor s p q) b lowPart N u

theorem joint_tail (N : ℕ) (b : Spare P) (bound : TwoFields.Anchors s p ξ G)
    (t : Tuning s ξ P)
    (r : exp 8 * (∑ i, cost (toll s p (q i)) (A i)) ≤ 1)
    {ρ : ℝ} (hs : 0 ≤ σ) (hr : 0 ≤ ρ) (split : σ + ρ = rateOut s) :
    ∃ X : AbsoluteComposition.Series J, cost (sitePrice p σ (q 0) hs) X ≤
      exp (-(ρ*dist (scaledSite l (q 1)) (scaledSite l (q 0)))) * (YMCS.Curvature.Jet.coefficient N / P.δ * P.t)^N ∧ ∀ u : J → ℂ, ∀ hu : ∀ j, ‖u j‖ ≤ 1,
      pairCorrection s P p A q G b u = pairBelow s P p A q G b N u +
        Evaluation.test (character u hu) X := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free l M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have old := TwoFields.joint_row s p G bound t
  have row := attach_row _ _ Prod.fst P b old (small s P p A q t.radius r)
  obtain ⟨X,a,y⟩ := taylor_remainder (alphabet s p A q G) P YMCS.Marked.Rows.right
    tag (factor s p q) b row (YMCS.Marked.Rows.support _ _ _)
    lowPart N hs hr (nn p q) (includes s p A q G)
    (span p q) (by rw [split]; exact allowance s p q) (contains p q)
  refine ⟨X,?_,y⟩
  simpa [cost,sitePrice,SpatialCost.actual,SpatialCost.positions,RowSubstitution.w,
    location,YMCS.Marked.Rows.right] using a

#print axioms joint_tail

end YMCS.Torus.Vacuum.Slice.BoundMarks
