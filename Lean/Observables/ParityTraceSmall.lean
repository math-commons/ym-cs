import ParityTraceCriterion
/-!
# Unit-field tolerances chosen before the separation and the mesh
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

open Aligned Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
variable {ht : 0 < τ} {hg : 0 < g} {ε : ℝ}
variable {n : ℕ}


theorem order_tolerance (hl : 3 ≤ l.val) (o : Odd l.val) (he : 0 < ε)
    (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L) (hg : 0 < g) (ht : 0 < τ)
    (v : ℕ+) (P : Controls) (b n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      ∀ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings),
        A.orderWindow t ht q δ b n →
          |A.traceBand t ht q b n + A.gaussianRemainder t ht q b n| < ε := by
  obtain ⟨K,k,h⟩ := uniform_lift ht
  obtain ⟨D,a,y⟩ := high_constant l ht
  let C := comparisonCost S D K g b n
  have f : Tendsto (fun x : ℝ => C*x) (𝓝[>] 0) (𝓝 0) :=
    by simpa using ((nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) |>
      (fun x => (tendsto_id.mono_left x).const_mul C))
  obtain ⟨δ,hδ,e⟩ := ((eventually_mem_nhdsWithin).and
    (f.eventually (gt_mem_nhds he))).exists
  refine ⟨δ,hδ,?_⟩
  have c := (((sep_limit L).comp (short_separation (by omega : 2 ≤ l.val) v)).mul_const
    (g/4)).const_mul (orderCost r)
  have d := (c.add_const δ).const_mul C
  rw [zero_mul,mul_zero,zero_add] at d
  filter_upwards [d.eventually (gt_mem_nhds e),eventually_ge_atTop b] with u e₀ hu
  filter_upwards [eventually_ge_atTop b] with w hw A t q u₀
  exact (A.trace_control t ht q k (h l o hl) δ (le_of_lt hδ) a y n hg hu hw u₀).trans_lt e₀

#print axioms order_tolerance
end YMCS.Torus.ParityClover.Grid
end
