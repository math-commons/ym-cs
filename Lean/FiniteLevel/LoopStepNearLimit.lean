import LoopStepNearBound
/-!
# No concentration on projected neighboring positions at fixed output level
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Near

variable {η ρ : ℝ} {α : Type*} {f : Filter α} {T a : α → ℕ → ℝ}

lemma eventually_prefix {P : ℕ → α → Prop} (h : ∀ i, ∀ᶠ x in f, P i x) (R : ℕ) :
    ∀ᶠ x in f, ∀ i, i < R → P i x := by
  induction R with
  | zero => exact Eventually.of_forall fun _ i hi => by omega
  | succ R ih =>
    filter_upwards [ih,h R] with x a b i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|r
    · exact a i l
    · exact r.symm ▸ b

theorem Rec.vanish (g : Rec η ρ) {M : ℝ}
    (bd : ∀ᶠ x in f, ∀ i, 0 ≤ T x i ∧ T x i ≤ M)
    (src : ∀ i, Tendsto (fun x => a x i) f (𝓝 0))
    (rec : ∀ i, ∀ᶠ x in f, ∃ n, T x i ≤ a x i +
            ρ * ∑ j ∈ range n, η^j * T x (i+1+j)) (i : ℕ) :
    Tendsto (fun x => T x i) f (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hp
  let ε : ℝ := δ / (2^i * 2)
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨R,hR⟩ := pow_unbounded_of_one_lt (M/ε) (by norm_num : (1:ℝ) < 2)
  have w : M ≤ ε*2^R := by
    rw [mul_comm]
    exact ((div_lt_iff₀ e).mp hR).le
  have h (u : ℕ) : ∀ᶠ x in f, ∃ n, T x u ≤ ε/2 +
            ρ * ∑ j ∈ range n, η^j * T x (u+1+j) := by
    filter_upwards [rec u,(src u).eventually (gt_mem_nhds (half_pos e))] with x r v
    obtain ⟨n,t⟩ := r
    exact ⟨n,t.trans (add_le_add v.le le_rfl)⟩
  filter_upwards [bd,eventually_prefix h R] with x b u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (b i).1]
  refine (g.finite e (fun j => (b j).2) w u i).trans_lt ?_
  have q : ε*2^i = δ/2 := by unfold ε; field_simp
  linarith

end Near
end Step

#print axioms Step.Near.eventually_prefix
#print axioms Step.Near.Rec.vanish

end YMCS.Torus.WilsonLoop.Time
