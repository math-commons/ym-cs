import StripCutWordOSContinuity
/-! A dense set of finite linear combinations, with strong continuity on the entire Hilbert space. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A : Law}
open UniformSpace.Completion

theorem total {P : Space A → Prop} (c : IsClosed {f | P f}) (z : P 0)
    (a : ∀ f g, P f → P g → P (f+g)) (m : ∀ (b : ℂ) f, P f → P (b • f))
    (h : ∀ x, P (state x)) (f : Space A) : P f := by
  refine induction_on f c fun u => ?_
  induction u using Finsupp.induction_linear with
  | zero => rw [UniformSpace.Completion.coe_zero]; exact z
  | add u v p q => rw [UniformSpace.Completion.coe_add]; exact a _ _ p q
  | single x b => rw [← Finsupp.smul_single_one x b,UniformSpace.Completion.coe_smul]; exact m _ _ (h x)

lemma finite_continuous (u : Pre A) : Continuous (fun s => T s (u : Space A)) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [UniformSpace.Completion.coe_zero,map_zero]; exact continuous_const
  | add u v p q =>
    simp only [UniformSpace.Completion.coe_add,map_add]
    exact p.add q
  | single x b =>
    rw [← Finsupp.smul_single_one x b,UniformSpace.Completion.coe_smul]
    simp only [map_smul]
    exact (continuous_const (y := b)).smul (state_continuous x)

theorem strong (f : Space A) : Continuous (fun s => T s f) := by
  obtain ⟨u,q,r⟩ := mem_closure_iff_seq_limit.mp (denseRange_coe f)
  have h : TendstoUniformly (fun n s => T s (u n)) (fun s => T s f) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε p => ?_
    filter_upwards [Metric.tendsto_nhds.mp r ε p] with n h
    intro s
    rw [dist_eq_norm,← map_sub]
    exact (T_contract _ _).trans_lt (by rw [← dist_eq_norm,dist_comm]; exact h)
  refine h.continuous (Eventually.frequently (.of_forall fun n => ?_))
  obtain ⟨a,e⟩ := q n
  rw [← e]
  exact finite_continuous a

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
