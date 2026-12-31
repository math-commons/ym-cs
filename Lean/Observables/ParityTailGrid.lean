import ParityReleaseGrid
import ParityTailTerminal
/-!
# Fixed stopping grid and both estimates along the clover histories
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)


theorem stop_grid (hg : 0 < g) :
    (t.frame (A.h.n+1)).grid = fun _ => topCount v := by
  funext c
  apply PNat.eq
  have e := t.lengths_scale c (A.physical_size t hg c) (A.h.n+1) le_rfl
  rw [← show (A.h.T (Fin.last A.h.n)).output = (t.frame (A.h.n+1)).scale from
    t.output _,A.endpt,stop,mul_div_cancel₀ _ (by positivity)] at e
  exact_mod_cast e

end Aligned

def CurlBounds (S : LadderScheme l τ 1) (ht : 0 < τ) (g : ℝ) (A c C : ℝ) : Prop :=
  ∀ {r : Rule S.setup} {L : ℝ} {hL : 0 < L} {v : ℕ+} {P : Controls} {u w : ℕ}
    (B : Aligned S r hL g v P u w) (t : B.Path) (T : t.Cores)
    (x y : YMCS.AnalyticHistory.Powers.Face (t.edge 0).first.grid),
    (∀ j, |t.highCov j (T j) x y| ≤ A / ((l.val:ℝ)^j.val)^3 *
      Real.exp (-c * (Torus.WilsonLoop.Marked.Ball.Slot.PairSum.gap
        (YMCS.AnalyticHistory.Powers.feet x)
        (YMCS.AnalyticHistory.Powers.feet y) / (l.val:ℝ)^j.val))) ∧
    |t.endCov ht T x y| ≤ Transport.stopCost (fun _ => topCount v) τ C /
      ((l.val:ℝ)^(u+w))^3

theorem curl_bounds (S : LadderScheme l τ 1) (ht : 0 < τ) (hg : 0 < g)
    {q : Setup l τ 0} {C : ℝ} (hc : 0 < C) (k : Transport.Priced q C) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ CurlBounds S ht g A c C := by
  obtain ⟨A,c,a,b,d⟩ := Transport.uniform S.setup ht hc k
  refine ⟨A,c,a,b,?_⟩
  intro r L hL v P u w B t T x y
  refine ⟨fun j => d t j (T j) x y,?_⟩
  have e := t.terminal_covariance ht T k x y
  rw [B.stop_grid t hg,B.length] at e
  exact e

#print axioms Aligned.stop_grid
#print axioms curl_bounds
end YMCS.Torus.ParityClover.Grid
end
