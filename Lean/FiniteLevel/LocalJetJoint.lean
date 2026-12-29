import LocalJetTaylor
import BoundMean
/-!
# The actual combined background and high alphabet gives a spatially priced pair series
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

def sitePrice (r : ℝ) (x : Site (fine l M)) (h : 0 ≤ r) :=
  w (TwoFields.whereAt p) h {scaledSite l x}

def pairCorrection (b : Spare P) (u : J → ℂ) :=
  pairMoment (alphabet s p A q G) P tag (factor s p q) b lowPart u

variable [Countable J]

theorem joint_pair (b : Spare P) (bound : TwoFields.Anchors s p ξ G)
    (t : Tuning s ξ P)
    (r : exp 8 * (∑ i, cost (toll s p (q i)) (A i)) ≤ 1)
    {ρ : ℝ} (hs : 0 ≤ σ) (hr : 0 ≤ ρ) (split : σ + ρ = rateOut s) :
    ∃ X : AbsoluteComposition.Series J, cost (sitePrice p σ (q 0) hs) X ≤
      exp (-(ρ*dist (scaledSite l (q 1)) (scaledSite l (q 0)))) * (P.t/(YMCS.Curvature.Jet.half P b).u)^2 ∧ ∀ u : J → ℂ, ∀ hu : ∀ j, ‖u j‖ ≤ 1,
      Evaluation.test (character u hu) X = pairCorrection s P p A q G b u := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free l M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have old := TwoFields.joint_row s p G bound t
  have row := attach_row _ _ Prod.fst P b old (small s P p A q t.radius r)
  obtain ⟨X,a,y⟩ := taylor_pair (alphabet s p A q G) P YMCS.Marked.Rows.right
    tag (factor s p q) b row (YMCS.Marked.Rows.support _ _ _)
    lowPart hs hr (nn p q) (includes s p A q G)
    (span p q) (by rw [split]; exact allowance s p q) (contains p q)
  refine ⟨X,?_,y⟩
  simpa [cost,sitePrice,SpatialCost.actual,SpatialCost.positions,RowSubstitution.w,
    location,YMCS.Marked.Rows.right] using a

#print axioms joint_pair

end YMCS.Torus.Vacuum.Slice.BoundMarks
