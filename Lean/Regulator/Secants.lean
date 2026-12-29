import FiniteMin
open Filter Topology
namespace YMCS.FiniteMin
noncomputable section
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable [FiniteDimensional ℝ E]

theorem directions {x : ℕ → E} (hx : ∀ n, x n ≠ 0) :
    ∃ (w : E) (φ : ℕ → ℕ), ‖w‖ = 1 ∧ Tendsto φ atTop atTop ∧
      Tendsto (fun n => ‖x (φ n)‖⁻¹ • x (φ n)) atTop (𝓝 w) := by
  have hu (n) : ‖x n‖⁻¹ • x n ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx n))]
  obtain ⟨w,hw,φ,hφ,h⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq hu
  exact ⟨w,φ,by simpa [Metric.mem_sphere] using hw, hφ.tendsto_atTop, h⟩

/-- Two tests suffice to differentiate a possibly discontinuous choice of
minimizer away from zero. Vertical accumulation is ruled out with vanishing
relative time. For all remaining directions use the time itself as scale. -/
theorem derivative {x : ℝ → E} (hx : x 0 = 0) (hc : Tendsto x (𝓝 0) (𝓝 0))
    (d : E)
    (vertical : ∀ (t s : ℕ → ℝ) (w : E), Tendsto t atTop (𝓝 0) →
      Tendsto s atTop (𝓝 0) → (∀ n, s n ≠ 0) →
      Tendsto (fun n => (s n)⁻¹ * t n) atTop (𝓝 0) →
      Tendsto (fun n => (s n)⁻¹ • x (t n)) atTop (𝓝 w) → w = 0)
    (regular : ∀ (t : ℕ → ℝ) (w : E), Tendsto t atTop (𝓝 0) →
      (∀ n, t n ≠ 0) → Tendsto (fun n => (t n)⁻¹ • x (t n)) atTop (𝓝 w) → w = d) :
    HasDerivAt x d 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, hx, sub_zero]
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  by_contra fail
  obtain ⟨t,ht,bad⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp fail).and_eventually self_mem_nhdsWithin)
  have ne (n) : t n ≠ 0 := (bad n).2
  have ht' := (tendsto_nhdsWithin_iff.mp ht).1
  let z (n) := (t n, x (t n))
  have nz (n) : z n ≠ 0 := fun e => ne n (congrArg Prod.fst e)
  obtain ⟨⟨c,w⟩,φ,unit,hφ,h⟩ := directions nz
  let s (n) := ‖z (φ n)‖
  have ns (n) : s n ≠ 0 := norm_ne_zero_iff.mpr (nz _)
  have hs : Tendsto s atTop (𝓝 0) := by
    have h0 : Tendsto z atTop (𝓝 0) := ht'.prodMk_nhds (hc.comp ht')
    have hh := (h0.comp hφ).norm
    rw [norm_zero] at hh
    exact hh
  rw [nhds_prod_eq] at h
  have hf : Tendsto (fun n => (s n)⁻¹ * t (φ n)) atTop (𝓝 c) := h.fst
  have hw : Tendsto (fun n => (s n)⁻¹ • x (t (φ n))) atTop (𝓝 w) := h.snd
  have nn : c ≠ 0 := by
    rintro rfl
    have e := vertical (t ∘ φ) s w (ht'.comp hφ) hs ns hf hw
    rw [e, show ((0:ℝ),(0:E)) = 0 from rfl, norm_zero] at unit
    exact zero_ne_one unit
  have hv : Tendsto (fun n => (t (φ n))⁻¹ • x (t (φ n))) atTop (𝓝 (c⁻¹ • w)) := by
    refine ((hf.inv₀ nn).smul hw).congr (fun n => ?_)
    rw [smul_smul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ (ns n), mul_one]
  rw [regular (t ∘ φ) _ (ht'.comp hφ) (fun _ => ne _) hv] at hv
  obtain ⟨n,hn⟩ := (hv.eventually hU).exists
  exact (bad (φ n)).1 hn

end
end YMCS.FiniteMin
