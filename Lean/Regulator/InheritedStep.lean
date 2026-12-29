import InsertedRotation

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
    (T : J → Series (Link.Letter M)) (B : Domain M) (D : Domain (fine l M))
    {K ρ r : ℝ} (hr : 0 < r) (a : Coarse.Ready s (C+K) P) (ht : readsOne q T hr)

variable [LinearOrder (Free l M)] [Countable J] (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure]
    {L : ℝ} (det : Family M)

include ht a in
/-- An arbitrary inherited interaction, with its full background
series. The cutoff is tuned to C+K. The cost of the new centered
term is L+1, independent of both C and K. -/
theorem inherited_step (hl : 2 ≤ l.val) (same : r = s.r)
    (base : Anchors s q C G) (k : 0 ≤ K)
    (x : AnalyticHistory.fits hr X K) (acc : accepts s q R) (inv : Invariant D ρ X)
    (rot : aligned s q G R T B D hr a ht ρ)
    (hd : ∀ y, cost (w (locate ∘ tail) hr.le {locate y}) (det y) ≤ L)
    (di : Invariant B ρ det) :
    let G' := G + inserted X R
    IntegralRow hr ρ L (Coarse.freshFamily s q G' μ T det P) (Coarse.removed s q G' μ T det P)
      (factor s q G' μ T det hr a.toTuning ht) ∧
    Invariant B ρ (Coarse.freshFamily s q G' μ T det P) := by
  subst r
  have z := inserted_bounds s q X R x k acc
  exact Coarse.common_rate s q _ μ T det hr B (add_sources s q base z) a ht hd di
    (pass_pairs s q G X R T B D hr a ht base k x acc inv rot) hl le_rfl

end
end YMCS.Torus.Vacuum.Slice.TwoFields
