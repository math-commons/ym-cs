import ParityFirstLimit
/-!
# The first conditional product has the same scaled continuum limit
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

variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)


variable {v : ℕ+} {m : ℝ} {u w : ℕ}

/-- On every grid in the family there is a first conditional step with control
from the unrestricted output law. Both parts of the first covariance vanish
with the mesh at fixed positive separation, even after coarse integration. -/
theorem integrated_first (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ m : ℝ, 0 ≤ m ∧
        ∀ u : ℕ, (∀ w, Nonempty (First S r hL g v m u w)) ∧
          (∀ n, ∀ᶠ w in atTop, firstBound S r hL g v m u w n) ∧
          ∀ o : ∀ w, First S r hL g v m u w,
            Tendsto (fun w => (o w).connected) atTop (𝓝 0) ∧
            Tendsto (fun w => (o w).direct) atTop (𝓝 0) ∧
            Tendsto (fun w => (o w).product.im / distance L (fraction (separationIndex v l u)))
              atTop (𝓝 (continuumOdd hL (separationIndex v l u) hg)) := by
  obtain ⟨l,S,r,hl,d,p,q⟩ := choose_rule ht
  refine ⟨l,S,r,hl,?_⟩
  have x : Tendsto (fun L : ℝ => L*g/4) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (t.mul_const g).div_const 4
  have y : Tendsto (fun L : ℝ => (L*g/4)^3) (𝓝[>] 0) (𝓝 0) := by simpa using x.pow 3
  filter_upwards [x.eventually (ge_mem_nhds zero_lt_one),
    y.eventually (ge_mem_nhds S.valid)] with L small size hL
  filter_upwards [first_family S r hL hg hl d p q small size] with v ready
  obtain ⟨m,hm,a⟩ := ready
  have l2 : 2 ≤ l.val := by omega
  refine ⟨m,hm,fun u => ⟨a u,first_bound S r hL hg l2 small hm u,fun o => ?_⟩⟩
  have e := first_vanish o hg l2 small hm
  exact ⟨e.1,e.2.1,first_product o hg l2 small hm⟩

#print axioms integrated_first
end YMCS.Torus.ParityClover.Grid
end
