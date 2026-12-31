import ParitySplitScale
/-!
# Finite linear response with the microscopic and continuum limits in order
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


/-- No hypotheses on a deletion of letters, reality of an effective
bulk vertex or sign of any term. The five integrals use data generated
by the actual signed conditional laws. -/
def accurate (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L) (hg : 0 < g)
    (v : ℕ+) (P : Controls) (ε : ℝ) (b : ℕ) :=
  ∀ᶠ u : ℕ in atTop, ∀ᶠ w : ℕ in atTop, ∃ (hu : b ≤ u) (hw : b ≤ w),
    Nonempty (Aligned S r hL g v P u w) ∧
    ∀ A : Aligned S r hL g v P u w, Nonempty A.Path ∧ ∀ t : A.Path, Nonempty t.Readings ∧
      ∀ y : t.Readings, |continuumOdd hL (separationIndex v l u) hg -
        ∑ i, A.splitCoeff hu hw t y i| < ε

variable {S r hL}

theorem fullFamily.accuracy (f : fullFamily S r hL g v P) (hl : 2 < l.val)
    (hg : 0 < g) (ε : ℝ) (he : 0 < ε)
    (quiet : outsideCost r * radius l b * (g/4) ≤ ε/3) :
    accurate S r hL hg v P ε b := by
  have e : 0 < ε/3 := by positivity
  have q := (phase_zero (P:=P) S r g L).comp (short_separation hl.le v)
  unfold accurate
  filter_upwards [q.eventually (gt_mem_nhds e),eventually_ge_atTop b] with u high hu
  have a := (scaled_limit (separationIndex v l u) hg hL).comp (fine_mesh hl.le)
  filter_upwards [(Metric.tendsto_nhds.mp a) _ e,eventually_ge_atTop b,
    eventually_gt_atTop (0:ℕ)] with w grid hw pos
  refine ⟨hu,hw,f.aligned (by omega),fun A => ⟨A.path_exists,fun t => ⟨t.readings,fun y => ?_⟩⟩⟩
  rw [Real.dist_eq,abs_sub_comm] at grid
  have k := A.split_error hu hw t y hl hg
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add grid
    (k.trans_lt (add_lt_add_of_lt_of_le high quiet))).trans_eq (by ring))

/-- Choose the width before taking the microscopic mesh limit at
each separation. It can even be chosen before the size of the cube. -/
theorem split_limit (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧ accurate S r hL hg v P ε b := by
  obtain ⟨l,S,r,hl,h⟩ := full_histories ht hg
  refine ⟨l,S,r,hl,fun ε he => ?_⟩
  filter_upwards [(outside_zero S r (by omega) g).eventually
    (ge_mem_nhds (by positivity : 0 < ε/3))] with b e
  filter_upwards [h] with L small hL
  filter_upwards [small hL] with v q
  obtain ⟨P,f⟩ := q
  exact ⟨P,f,f.accuracy (by omega) hg ε he e⟩

#print axioms fullFamily.accuracy
#print axioms split_limit
end YMCS.Torus.ParityClover.Grid
end
