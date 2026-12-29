import StripCutTrace
/-! Ordered heat weights converge on the full sequence, including indices that become zero. No choice of eigenvectors is asserted. -/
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

lemma Data.cluster (d : Data f W) :
    ∃ Y : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (W ∘ φ) atTop (𝓝 Y) := by
  obtain ⟨D,_,_,r⟩ := d.bound (t := 1) one_pos
    (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds)
  have h : ∀ᶠ i in atTop, W i ∈ Set.Icc (0 : ℕ → ℝ) D := by
    filter_upwards [r] with i k
    refine ⟨d.nn i,fun j => ?_⟩
    simpa only [rpow_one,Real.norm_of_nonneg (d.nn i j)] using k j
  obtain ⟨Y,_,φ,m,l⟩ := isCompact_Icc.tendsto_subseq' h.frequently
  exact ⟨Y,φ,m,l⟩

lemma Data.power_limit (d : Data f W) (e : Tendsto W atTop (𝓝 Y))
    (p : 0 < t) (q : Tendsto u atTop (𝓝 t)) :
    Summable (power Y t) ∧ (∀ᶠ i in atTop, Summable (power (W i) (u i))) ∧
    Tendsto (fun i => traceAt (W i) (u i)) atTop (𝓝 (traceAt Y t)) := by
  obtain ⟨D,_,s,r⟩ := d.bound p q
  have z (j : ℕ) : Tendsto (fun i => power (W i) (u i) j) atTop (𝓝 (power Y t j)) :=
    (tendsto_pi_nhds.mp e j).rpow q (.inr p)
  exact ⟨Summable.of_norm_bounded s (fun j => le_of_tendsto (z j).norm (r.mono fun _ h => h j)),
    r.mono fun _ h => Summable.of_norm_bounded s h,tendsto_tsum_of_dominated_convergence s z r⟩

lemma Data.identify (d : Data f W) (e : Tendsto W atTop (𝓝 Y)) :
    HeatList f Y := by
  have g := tendsto_pi_nhds.mp e
  refine ⟨fun j => ge_of_tendsto (g j) (.of_forall fun i => d.nn i j),
    fun i j b => le_of_tendsto_of_tendsto (g j) (g i) (.of_forall fun n => d.down n b),?_⟩
  intro t p
  obtain ⟨u,q,_,z⟩ := d.samples t p
  obtain ⟨h,_,l⟩ := d.power_limit e p q
  exact (tendsto_nhds_unique l z) ▸ h.hasSum

theorem Data.ordered (d : Data f W) (h : HeatList f X) :
    Tendsto W atTop (𝓝 X) := by
  apply tendsto_of_subseq_tendsto
  intro φ b
  obtain ⟨Y,ψ,k,v⟩ := (d.restrict b).cluster
  have s := ((d.restrict b).restrict k.tendsto_atTop).identify v
  have a := s.unique h (Frequently.of_forall fun _ => rfl)
  subst Y
  exact ⟨ψ,v⟩

theorem Data.trace (d : Data f W) (h : HeatList f X)
    (p : 0 < t) (q : Tendsto u atTop (𝓝 t)) :
    (∀ᶠ i in atTop, Summable (power (W i) (u i))) ∧
    Tendsto (fun i => traceAt (W i) (u i)) atTop (𝓝 (exp (f t))) := by
  have a := (d.power_limit (d.ordered h) p q).2
  have b : traceAt X t = exp (f t) := (h.2.2 t p).tsum_eq
  exact ⟨a.1,b ▸ a.2⟩

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
