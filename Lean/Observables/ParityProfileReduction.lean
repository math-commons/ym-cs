import ParityProfileExact
/-!
# The remaining signed comparison for the level-one clovers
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


open Profile

theorem Profile.comparison_iff (b u w : ℕ) :
    Profile.comparison S r hL g v P b u w ↔
    witnessed S r hL g v P u w b (model (separationIndex v l u) g (meshIndex l w) + reserve g) := by
  constructor
  · rintro ⟨A,t,q,c,m,e⟩
    exact ⟨A,t,q,c,(m.valid c).trans e⟩
  rintro ⟨A,t,q,c,e⟩
  exact ⟨A,t,q,c,A.exactCandidate t q b,(A.exact_upper t q c b).trans_le e⟩

/-- The finite comparisons use one fixed band at one fixed positive
separation. The mesh is then refined without changing either.
The last implication is conditional on the comparison. -/
theorem parity_reduction (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        (finiteTest S r hL g v P ↔
          ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ u in atTop, curve hL hg v l u ≤ -ε) ∧
        ∀ᶠ b in atTop, ∀ᶠ u in atTop, (∃ᶠ w in atTop, Profile.comparison S r hL g v P b u w) →
          curve hL hg v l u ≤ -(reserve g/2) ∧ Signal hg (geom (separationIndex v l u) hL) := by
  obtain ⟨l,S,r,hl,h⟩ := full_histories ht hg
  refine ⟨l,S,r,hl,?_⟩
  have x : Tendsto (fun L : ℝ => L*g/4) (𝓝[>] 0) (𝓝 0) := by
    have u : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (u.mul_const g).div_const 4
  filter_upwards [h,x.eventually (ge_mem_nhds zero_lt_one)] with L small size hL
  filter_upwards [small hL] with v q
  obtain ⟨P,f⟩ := q
  exact ⟨P,f,finite_iff f (by omega) hg size,Profile.compare (by omega) hg size r P v⟩

#print axioms Profile.comparison_iff
#print axioms parity_reduction
end YMCS.Torus.ParityClover.Grid
end
