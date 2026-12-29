import DualBirth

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
variable [LinearOrder (Free l M)] (μ : Measure Colour.Triple)
    (T : J → Series (Link.Letter M)) (det : Family M)
    {r ρ L : ℝ} (hr : 0 < r) (B : Domain M)

variable [Countable J] [μ.IsAddHaarMeasure]
    (b : Anchors s q C G) (a : Tuning s C P) (ht : readsOne q T hr)

def factor (u : InputValue M) :=
  Complex.exp (∑ y, evaluate u (det y)) *
    integralAt s G a (fun j => evaluate u (T j))
      (fun j => (contract u (T j)).trans (reads_norm q T hr ht j)) univ μ

include b in
/-- From the joint exponent with its high-degree cut through
the exact conditioned integral to the next centered action. -/
theorem supply (h : r ≤ s.r/2) (t : P.t ≤ packCut l P.u)
    (hd : ∀ y, cost (w (locate ∘ tail) hr.le {locate y}) (det y) ≤ L)
    (di : Invariant B ρ det) (rot : physicalPair s q G T B P ρ) :
    IntegralRow hr ρ L (earned s q G μ T det P) (constantPart s q G μ T det P)
      (factor s q G μ T det hr a ht) ∧
    Invariant B ρ (earned s q G μ T det P) := by
  refine ⟨?_,invariant s q G μ T det hr B b a ht di rot⟩
  have matchAll : Match (input s q G) P external T (rebate s q) ρ := by
    intro c
    filter_upwards [local_pairs B ρ c] with p u
    exact rot _ _ u
  have hZ : factor s q G μ T det hr a ht = fun u : InputValue M =>
      Complex.exp (∑ y, evaluate u (det y)) *
      actual (input s q G) P μ univ (TaylorLog.decorate external
        (fun j => evaluate u (T j)) (rebate s q)) := by
    funext u
    exact congrArg (_ * ·) (actual_eq s q G b a _ (fun j =>
      (contract u (T j)).trans (reads_norm q T hr ht j)) univ μ).symm
  rw [hZ]
  exact IntegralRow.high (input s q G) P μ triple_dim a.slack external (rebate s q)
    (projectPoint l) T ht (lift_cost s h) (slot_positions q)
    cellOf (fun _ => rfl) det hd (pack P.tp (P.tp.trans a.slack) t)
    (budget s q G b a) (fun _ => Metric.diam_nonneg) (links s q G) (covers q)
    (rebate_bound s q) (physical s q G) di.germ matchAll

end
end YMCS.Torus.Vacuum.Slice.TwoFields
