import ParityProfileCandidate
/-!
# A matrix estimate sufficient for the strictly signed interacting continuum response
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

/-- This is a finite lattice inequality. The comparison is an upper
bound, so a more negative response needs no two-sided error estimate. -/
def comparison (g : ℝ) (v : ℕ+) (P : Controls) (b u w : ℕ) :=
  ∃ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings) (c : t.Expansions)
      (m : A.Candidate t q b),
    m.upper c ≤ model (separationIndex v l u) g (meshIndex l w) + reserve g

variable {S r hL}

theorem compare_fixed (hl : 2 ≤ l.val) (hg : 0 < g) (small : L*g/4 ≤ 1)
    (err : charge S r P g L v u b ≤ reserve g / 2)
    (pass : ∃ᶠ w in atTop, comparison S r hL g v P b u w) :
    curve hL hg v l u ≤ -(reserve g/2) ∧ Signal hg (geom (separationIndex v l u) hL) := by
  have t : ∃ᶠ w in atTop, witnessed S r hL g v P u w b (-(reserve g)) := by
    refine pass.mono ?_
    rintro w ⟨A,t,q,c,m,x⟩
    refine ⟨A,t,q,c,(m.valid c).trans (x.trans ?_)⟩
    linarith only [model_bound (separationIndex v l u) hg (meshIndex l w)]
  exact ⟨(finite_margin hl hg small t).trans (by linarith only [err]),
    fixed_signal hl hg small t (by linarith only [err,reserve_pos hg])⟩

theorem compare (hl : 2 ≤ l.val) (hg : 0 < g) (small : L*g/4 ≤ 1)
    (r : Rule S.setup) (P : Controls) (v : ℕ+) :
    ∀ᶠ b in atTop, ∀ᶠ u in atTop, (∃ᶠ w in atTop, comparison S r hL g v P b u w) →
      curve hL hg v l u ≤ -(reserve g/2) ∧ Signal hg (geom (separationIndex v l u) hL) := by
  have p : 0 < reserve g/4 := div_pos (reserve_pos hg) (by norm_num)
  filter_upwards [(radius_limit hl (coefficient r g)).eventually (ge_mem_nhds p)] with b d
  have y := (price_zero S r P g L).comp (short_separation hl v)
  filter_upwards [y.eventually (ge_mem_nhds p)] with u h
  exact compare_fixed hl hg small ((add_le_add h d).trans_eq (by ring))

#print axioms compare_fixed
#print axioms compare
end Profile
end YMCS.Torus.ParityClover.Grid
end
