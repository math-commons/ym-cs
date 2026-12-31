import ParityTraceBand
/-!
# The continuum error can be tested on a finite recent window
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

def traceValues (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (ht : 0 < τ) (v : ℕ+) (P : Controls) (b n u w : ℕ) : Set ℝ :=
  {x | ∃ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings),
    t.SharedReadings q ∧ x = A.traceBand t ht q b n}

def traceAccurate (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (hg : 0 < g) (ht : 0 < τ) (v : ℕ+) (P : Controls) (b n : ℕ) (ε : ℝ) :=
  ∀ᶠ u in atTop, ∀ᶠ w in atTop,
    (traceValues S r hL g ht v P b n u w).Nonempty ∧
    ∀ x ∈ traceValues S r hL g ht v P b n u w,
      |targetError hL (separationIndex v l u) hg (meshIndex l w) - x| < ε

theorem reduce_old_triple (hl : 3 ≤ l.val) (o : Odd l.val) (he : 0 < ε)
    (wide : 2 * radialCost S.setup ≤ stop L g v)
    (f : ∀ᶠ n in atTop, residualAccurate S r hL hg ht v P b n (ε/2)) :
    ∀ᶠ n in atTop, traceAccurate S r hL hg ht v P b n ε := by
  obtain ⟨K,k,h⟩ := uniform_lift ht
  obtain ⟨p,kp⟩ := pow_unbounded_of_one_lt (2*K^2) (by norm_num : (1:ℝ) < 2)
  obtain ⟨γ,D,s⟩ := Carry.Phase.spatial_exists S.setup ht
  have l₀ : (1:ℝ) < l.val := by exact_mod_cast (show 1 < l.val by omega)
  have a : Tendsto (fun n : ℕ => traceBandPrice r D g b / (l.val:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt l₀)
  filter_upwards [f,a.eventually (gt_mem_nhds (half_pos he))] with n f₀ e
  filter_upwards [f₀,eventually_ge_atTop b] with u m hu
  filter_upwards [m,eventually_ge_atTop (b+n)] with w hw g₀
  obtain ⟨⟨_,A,t,q,bq,_⟩,test⟩ := hw
  refine ⟨⟨_,A,t,q,bq,rfl⟩,?_⟩
  rintro _ ⟨A,t,q,bq,rfl⟩
  have y := test _ ⟨A,t,q,bq,rfl⟩
  have z := A.trace_band t ht q wide k (h l o hl) s bq n kp.le hg hu g₀
  exact (abs_sub_le _ (A.residualBand t ht q b n) _).trans_lt
    ((add_lt_add y (z.trans_lt e)).trans_eq (add_halves ε))

#print axioms reduce_old_triple
end YMCS.Torus.ParityClover.Grid
end
