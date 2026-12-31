import ParityLagScale
/-!
# A fixed number of outer steps and preceding source terms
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
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}

def lagAccurate (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L) (hg : 0 < g)
    (v : ℕ+) (P : Controls) (ε : ℝ) (b : ℕ) :=
  ∀ᶠ u : ℕ in atTop, ∀ᶠ w : ℕ in atTop, ∃ (hu : b ≤ u) (hw : b ≤ w), b+b ≤ w ∧
    Nonempty (Aligned S r hL g v P u w) ∧
    ∀ A : Aligned S r hL g v P u w, Nonempty A.Path ∧ ∀ t : A.Path, Nonempty t.Readings ∧
      Nonempty t.Expansions ∧ Nonempty (t.Views b) ∧
      ∀ y : t.Readings, ∀ c : t.Expansions, ∀ V : t.Views b, |continuumOdd hL (separationIndex v l u) hg -
        ∑ i, A.lagCoeff hu hw t y c V i| < ε

variable {S r hL}

theorem fullFamily.lag_accuracy (f : fullFamily S r hL g v P) (hl : 2 < l.val)
    (hg : 0 < g) (ε : ℝ) (he : 0 < ε)
    (small : L*g/4 ≤ 1) (quiet : (outsideCost r * radius l b + allCost r * radius l b) * (g/4) ≤ ε/3) :
    lagAccurate S r hL hg v P ε b := by
  have e : 0 < ε/3 := by positivity
  have q := (lag_zero (P:=P) S r g L).comp (short_separation hl.le v)
  unfold lagAccurate
  filter_upwards [q.eventually (gt_mem_nhds e),eventually_ge_atTop b] with u high hu
  have a := (scaled_limit (separationIndex v l u) hg hL).comp (fine_mesh hl.le)
  filter_upwards [(Metric.tendsto_nhds.mp a) _ e,eventually_ge_atTop b,
    eventually_ge_atTop (b+b),eventually_gt_atTop (0:ℕ)] with w grid hw far pos
  refine ⟨hu,hw,far,f.aligned (by omega),
    fun A => ⟨A.path_exists,fun t => ⟨t.readings,t.expansions,t.has_views b,fun y c V => ?_⟩⟩⟩
  rw [Real.dist_eq,abs_sub_comm] at grid
  have k := A.lag_error hu hw t y c V far hl hg small
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add grid
    (k.trans_lt (add_lt_add_of_lt_of_le high quiet))).trans_eq (by ring))

/-- Choose the width before taking the microscopic mesh limit at
each separation. It can even be chosen before the size of the cube. -/
theorem finite_history (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧ lagAccurate S r hL hg v P ε b := by
  obtain ⟨l,S,r,hl,h⟩ := full_histories ht hg
  refine ⟨l,S,r,hl,fun ε he => ?_⟩
  have cost := radius_zero (l:=l) (by omega)
  have m := ((cost.const_mul (outsideCost r)).add (cost.const_mul (allCost r))).mul_const (g/4)
  simp only [mul_zero,add_zero,zero_mul] at m
  filter_upwards [m.eventually
    (ge_mem_nhds (by positivity : 0 < ε/3))] with b e
  have x : Tendsto (fun L : ℝ => L*g/4) (𝓝[>] 0) (𝓝 0) := by
    have u : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (u.mul_const g).div_const 4
  filter_upwards [h,x.eventually (ge_mem_nhds zero_lt_one)] with L small size hL
  filter_upwards [small hL] with v q
  obtain ⟨P,f⟩ := q
  exact ⟨P,f,f.lag_accuracy (by omega) hg ε he size e⟩


#print axioms fullFamily.lag_accuracy
#print axioms finite_history
end YMCS.Torus.ParityClover.Grid
end
