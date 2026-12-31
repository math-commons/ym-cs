import ParityProfileTest
/-!
# A necessary and sufficient strict-margin test with only finite lattices in the hypothesis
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


namespace Profile
variable {S r hL} {hg : 0 < g}

def finiteTest (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (v : ℕ+) (P : Controls) :=
  ∃ (b : ℕ) (ε : ℝ), 0 < ε ∧ ∃ᶠ u : ℕ in atTop, ∃ᶠ w : ℕ in atTop,
    witnessed S r hL g v P u w b (-ε - charge S r P g L v u b)

theorem finite_iff (f : fullFamily S r hL g v P) (hl : 2 < l.val) (hg : 0 < g)
    (small : L*g/4 ≤ 1) :
    finiteTest S r hL g v P ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ u in atTop, curve hL hg v l u ≤ -ε := by
  constructor
  · rintro ⟨b,ε,p,t⟩
    refine ⟨ε,p,t.mono fun u h => ?_⟩
    exact (finite_margin hl.le hg small h).trans_eq (sub_add_cancel _ _)
  rintro ⟨ε,p,t⟩
  have e : 0 < ε/8 := by positivity
  obtain ⟨b,d⟩ := ((radius_limit hl.le (coefficient r g)).eventually (gt_mem_nhds e)).exists
  have y := (price_zero S r P g L).comp (short_separation hl.le v)
  refine ⟨b,ε/4,by positivity,(t.and_eventually (y.eventually (gt_mem_nhds e))).mono ?_⟩
  rintro u ⟨h,s⟩
  have k : charge S r P g L v u b < ε/8+ε/8 := add_lt_add s d
  have w := (scaled_limit (separationIndex v l u) hg hL).comp (fine_mesh hl.le)
  apply Eventually.frequently
  filter_upwards [(Metric.tendsto_nhds.mp w) _ e,eventually_gt_atTop (0:ℕ)] with j x hj
  obtain ⟨A⟩ := f.aligned (u:=u) (w:=j) (by omega)
  obtain ⟨t⟩ := A.path_exists
  obtain ⟨q⟩ := t.readings
  obtain ⟨c⟩ := t.expansions
  refine ⟨A,t,q,c,?_⟩
  let m := separationIndex v l u
  have a : |scaled m (meshIndex l j) g hL - curve hL hg v l u| < ε/8 := by
    rw [Real.dist_eq] at x
    exact x
  have z : |scaled m (meshIndex l j) g hL - A.measuredBand t q c b| ≤
    charge S r P g L v u b := A.sampled_error t q c hg small b
  linarith only [k,p,h,(abs_lt.mp a).2,(abs_le.mp z).1]

theorem finite_profile (f : fullFamily S r hL g v P) (hl : 2 < l.val) (hg : 0 < g)
    (small : L*g/4 ≤ 1) (D : Run S r hL hg v P) :
    finiteTest S r hL g v P ↔ ∃ m y, Limit D m y ∧
      ∃ b, subtotal y b < -bound l (coefficient r g) b :=
  (finite_iff f hl hg small).trans (sign_iff hl small D)

#print axioms finite_iff
#print axioms finite_profile
end Profile
end YMCS.Torus.ParityClover.Grid
end
