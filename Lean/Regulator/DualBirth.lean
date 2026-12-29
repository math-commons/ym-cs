import CellPack
import RealDomains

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

def earned (P : Parameters) : Family M :=
  birth (input s q G) P μ external T det cellOf (rebate s q)

def constantPart (P : Parameters) :=
  scalar det cellOf (fun x => subst
    (output (input s q G) P μ external (rebate s q) x) T)

def physicalPair (P : Parameters) (ρ : ℝ) :=
  ∀ u z, Related B ρ u z →
    Rotated (input s q G) P (decorated external T (rebate s q) u)
      (decorated external T (rebate s q) z)

def readsOne :=
  ∀ j, cost (w (locate ∘ tail) hr.le {projectPoint l (q j)}) (T j) ≤ 1

omit [LinearOrder (Free l M)] in
lemma reads_norm (h : readsOne q T hr) (j : J) : ‖T j‖ ≤ 1 :=
  (boundNorm _ _).trans (h j)

omit [LinearOrder (Free l M)] in
lemma lift_cost (h : r ≤ s.r/2) (x y : Point (fine l M) 1) :
    r * dist (projectPoint l x) (projectPoint l y) ≤ s.r/2 * dist x y :=
  mul_le_mul h (parent_lip l x y) dist_nonneg (half_pos s.disk.data.pos).le

variable [Countable J] [μ.IsAddHaarMeasure]
    (b : Anchors s q C G) (a : Tuning s C P) (ht : readsOne q T hr)
    (di : Invariant B ρ det) (rot : physicalPair s q G T B P ρ)

include b a ht di rot in
theorem invariant : Invariant B ρ (earned s q G μ T det P) := by
  intro u z h y
  have g := JointMasks.plain (rate_pos s).le (nonneg q) (allowance s q)
  exact OutputRow.pairs (input s q G) P μ triple_dim (joint_row s q G b a) a.slack
    external g T (reads_norm q T hr ht) det cellOf (physical s q G) h.1 h.2.1
    (di u z h) (rot u z h) y

end
end YMCS.Torus.Vacuum.Slice.TwoFields
