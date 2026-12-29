import CoarseBirth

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

include b hd di rot in
/-- One physical insertion into the window iteration. A half rate
in fine units buys at least the original rate in coarse units. -/
theorem common_rate (hl : 2 ≤ l.val) (h : r ≤ s.r) :
    IntegralRow hr ρ L (freshFamily s q G μ T det P) (removed s q G μ T det P)
      (factor s q G μ T det hr a.toTuning ht) ∧
    Invariant B ρ (freshFamily s q G μ T det P) := by
  refine ⟨?_,real_pairs s q G μ T det hr B b a ht di rot⟩
  have mr : Match (weighted s q G) P external T (multiplier s q) ρ := by
    intro c
    filter_upwards [local_pairs B ρ c] with p u
    exact same_rotation s q G T B rot _ _ u
  have e : factor s q G μ T det hr a.toTuning ht = fun u : InputValue M =>
      Complex.exp (∑ y, evaluate u (det y)) *
      actual (weighted s q G) P μ univ (TaylorLog.decorate external
        (fun j => evaluate u (T j)) (multiplier s q)) := by
    funext u
    exact congrArg (_ * ·) (read s q G b a _ (fun j =>
      (contract u (T j)).trans (reads_norm q T hr ht j)) univ μ).symm
  rw [e]
  exact IntegralRow.high (weighted s q G) P μ triple_dim a.slack external (multiplier s q)
    (p := root) (q := place q) (L := positions q) id T ht
    (fun x y => mul_le_mul_of_nonneg_right (h.trans (no_loss s hl)) dist_nonneg)
    (slots q) cellOf (fun _ => rfl) det hd (pack P.tp (P.tp.trans a.slack) a.grouped)
    (budget s q G b a) (size_nn q) (contains s q G) (cover q)
    (reduction s q) (physical_input s q G) di.germ mr

end Coarse
end
end YMCS.Torus.Vacuum.Slice.TwoFields
