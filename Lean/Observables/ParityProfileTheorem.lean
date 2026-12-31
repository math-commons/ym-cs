import ParityProfileCriterion
/-!
# Subsequential profiles for the interacting level-one continuum clovers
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

theorem profiles (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        (∀ minimum : ℕ → ℕ, ∃ D : Profile.Run S r hL hg v P, ∀ u, minimum u ≤ (D u).w) ∧
        ∀ D : Profile.Run S r hL hg v P,
          (∀ a : ℕ → ℕ, Tendsto a atTop atTop →
            ∃ y f, StrictMono f ∧ Profile.Limit D (a ∘ f) y) ∧
          ((∃ ε : ℝ, 0 < ε ∧ ∃ᶠ u in atTop, curve hL hg v l u ≤ -ε) ↔
            ∃ m y, Profile.Limit D m y ∧ ∃ b, subtotal y b < -Profile.bound l (Profile.coefficient r g) b) := by
  obtain ⟨l,S,r,hl,h⟩ := full_histories ht hg
  refine ⟨l,S,r,hl,?_⟩
  have x : Tendsto (fun L : ℝ => L*g/4) (𝓝[>] 0) (𝓝 0) := by
    have u : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (u.mul_const g).div_const 4
  filter_upwards [h,x.eventually (ge_mem_nhds zero_lt_one)] with L small size hL
  filter_upwards [small hL] with v q
  obtain ⟨P,f⟩ := q
  exact ⟨P,f,Profile.can_choose (by omega) hg f,fun D =>
    ⟨fun _ ha => Profile.extract (by omega) size D ha,Profile.sign_iff (by omega) size D⟩⟩

#print axioms profiles
end YMCS.Torus.ParityClover.Grid
end
