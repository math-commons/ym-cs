import ParityStartLimit
/-!
# An unconditional microscopic result on the signed level-one grids

Arbitrarily short physical separations admit arbitrarily fine grids
where all three estimates apply to the signed starting law. Smallness
of this first connected increment says nothing by itself about the
sum of the increments near the scale of separation.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open PairStep.Inherited YMCS.Curvature YMCS.Curvature.Scales
variable (S : LadderScheme l τ 1)

variable (m : ℕ+) (j : ℕ) (hL : 0 < L)

def microscopic (g ε : ℝ) :=
  ∃ s : PairStep 1, started S (clusterSample m j hL g) (meshRatio l j) s ∧
    meshRatio l j = running (L:=L) m g * s.output ∧
    ∃ v : FirstRows s, ‖s.value‖ < ε ∧ ‖s.value - v.directBase‖ < ε ∧
      ‖s.value - (v.directBase + v.directResponse)‖ < ε

theorem start_limit (hl : 32 ≤ l.val) (hg : 0 < g)
    (fine : ∃ᶠ j in atTop, onGrid S m j hL g) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ j in atTop, microscopic S m j hL g ε := by
  have b (r : ℕ) := (initialPrice_limit S hl (running (L:=L) m g) r).eventually
    (gt_mem_nhds hε)
  refine (fine.and_eventually ((b 0).and ((b 1).and (b 2)))).mono ?_
  rintro j ⟨o,q,f,u⟩
  obtain ⟨s,y,c⟩ := start S m j hL (by omega) hg o
  obtain ⟨v⟩ := rows s
  obtain ⟨a,b,d⟩ := start_three S y c v
  exact ⟨s,y,c,v,a.trans_lt q,b.trans_lt f,d.trans_lt u⟩

theorem first_step (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1), 32 ≤ l.val ∧
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∃ᶠ m : ℕ+ in atTop,
      ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, microscopic S m j hL g ε := by
  obtain ⟨l,B,hl,gen⟩ := initial_scheme ht
  refine ⟨l,B,hl,?_⟩
  have t : Tendsto (fun L : ℝ => (L*g/4)^3) (𝓝[>] 0) (𝓝 0) := by
    have u : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((u.mul_const g).div_const 4).pow 3)
  filter_upwards [t.eventually (ge_mem_nhds B.valid)] with L size hL
  obtain ⟨r,avail⟩ := (signed_start B hg hL gen size).exists
  exact (arbitrarily_fine B hL (by omega) avail).mono fun m f => start_limit B m hL hl hg f

#print axioms first_step
end YMCS.Torus.ParityClover.Grid
end
