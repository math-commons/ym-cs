import CommonRate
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

/-- Local size of the conditioned log before subtracting its constant.
The deterministic Hessian and fermion factors are excluded. -/
def rawHigh (P : Parameters) : Family M :=
  YMCS.AnalyticHistory.raw 0 cellOf (fun x => subst
    (output (weighted s q G) P μ external (multiplier s q) x) T)

def highPrice (l : ℕ+) (u : ℝ) := 3 * (l.val:ℝ)^3 / u^2

include b a ht in
theorem fresh_price (hl : 2 ≤ l.val) (h : r ≤ s.r) :
    YMCS.AnalyticHistory.fits hr (rawHigh s q G μ T P) (highPrice l P.u * P.t^2) := by
  obtain ⟨price,_⟩ := OutputRow.through (weighted s q G) P μ triple_dim a.slack external
    (locate ∘ tail) id hr.le ht
    (fun x y => mul_le_mul_of_nonneg_right (h.trans (no_loss s hl)) dist_nonneg)
    (slots q) (budget s q G b a) (size_nn q) (contains s q G) (cover q)
    (reduction s q)
  intro y
  rw [rawHigh,YMCS.AnalyticHistory.raw,Pi.zero_apply,zero_add]
  refine (sumCost _ _ _).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => (P.t/P.u)^2) ?_) ?_
  · intro x hx
    have e := price x
    rw [root,(mem_filter.mp hx).2] at e
    exact e
  · rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ 3*(l.val:ℝ)^3 * (P.t/P.u)^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cell_size (l := l) y) (sq_nonneg _)
      _ = _ := by unfold highPrice; ring

end Coarse
end
end YMCS.Torus.Vacuum.Slice.TwoFields
