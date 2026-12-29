import UntrimmedCost
set_option autoImplicit false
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

namespace Coarse

open YMCS.AnalyticHistory YMCS.OutputRow YMCS.Ward YMCS.Ward.Link
variable [LinearOrder (Free l M)]

variable (μ : Measure Colour.Triple) (T : J → Series (Link.Letter M)) (det : Family M)
  {r ρ L : ℝ} (hr : 0 < r) (B : Domain M)

variable [Countable J] [μ.IsAddHaarMeasure] (b : Anchors s q C G)
    (a : Ready s C P) (ht : readsOne q T hr)
    (hd : ∀ y, cost (w (locate ∘ tail) hr.le {locate y}) (det y) ≤ L)
    (di : Invariant B ρ det) (rot : physicalPair s q G T B P ρ)

def trimRows (X : Family M) : Family M := fun y => YMCS.AnalyticHistory.trim (X y)

omit [Countable J] [μ.IsAddHaarMeasure] in
lemma read_fresh (P : Parameters) (u : RealAngles M) (hu : Scalar.fitsUnit u) :
    removed s q G μ T det P + (∑ y, Scalar.value (freshFamily s q G μ T det P y) u) =
      (∑ y, Scalar.value (det y) u) + ∑ y, Scalar.value (rawHigh s q G μ T P y) u := by
  simp only [removed,freshFamily,birth,YMCS.AnalyticHistory.scalar,fresh,rawHigh,
    ← Scalar.read _ _ hu,← sum_add_distrib,test_trim]
  exact sum_congr rfl fun _ _ => by simp [YMCS.AnalyticHistory.raw]

omit [Countable J] [μ.IsAddHaarMeasure] in
lemma trim_high (P : Parameters) :
    trimRows (rawHigh s q G μ T P) = freshFamily s q G μ T 0 P := rfl

include b a ht rot in
theorem trim_invariant : Invariant B ρ (trimRows (rawHigh s q G μ T P)) := by
  rw [trim_high]
  apply real_pairs s q G μ T 0 hr B b a ht _ rot
  intro u v hv y
  simp only [Pi.zero_apply,← Scalar.read _ _ hv.1,← Scalar.read _ _ hv.2.1,map_zero]

end Coarse
end
end YMCS.Torus.Vacuum.Slice.TwoFields
