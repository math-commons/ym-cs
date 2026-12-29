import CoarseIntegral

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

def freshFamily (P : Parameters) : Family M :=
  birth (weighted s q G) P μ external T det cellOf (multiplier s q)

def removed (P : Parameters) :=
  scalar det cellOf (fun x => subst
    (output (weighted s q G) P μ external (multiplier s q) x) T)

omit [LinearOrder (Free l M)] in
lemma no_loss (hl : 2 ≤ l.val) : s.r ≤ rateOut s := by
  have k : 2 ≤ (l.val:ℝ) := by exact_mod_cast hl
  rw [rateOut]
  nlinarith [s.disk.data.pos]

variable [Countable J] [μ.IsAddHaarMeasure]
    (b : Anchors s q C G) (a : Ready s C P) (ht : readsOne q T hr)
    (di : Invariant B ρ det) (rot : physicalPair s q G T B P ρ)

omit [Countable J] in
include rot in
lemma same_rotation (u z : RealAngles M) (h : Related B ρ u z) :
    Rotated (weighted s q G) P (decorated external T (multiplier s q) u)
      (decorated external T (multiplier s q) z) :=
  same_pair s q G P (background T u) (background T z) (rot u z h)

include b a ht di rot in
theorem real_pairs : Invariant B ρ (freshFamily s q G μ T det P) := by
  intro u z h y
  have g := JointMasks.plain (rate_pos s).le (size_nn q) (reduction s q)
  exact OutputRow.pairs (weighted s q G) P μ triple_dim (RootCount.row (budget s q G b a)) a.slack
    external g T (reads_norm q T hr ht) det cellOf (physical_input s q G) h.1 h.2.1
    (di u z h) (same_rotation s q G T B rot u z h) y

end Coarse
end
end YMCS.Torus.Vacuum.Slice.TwoFields
