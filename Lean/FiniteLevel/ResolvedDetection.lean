import ResolvedTheory
/-!
# Uniform finite detection for independent limiting rows
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Resolved

variable {ι : Type} [Fintype ι]
variable {a : ℕ → ι → ℕ → ℂ} {b : ι → ℕ → ℂ}

theorem finite_detection (p : ∀ i j, Tendsto (fun n => a n i j) atTop (𝓝 (b i j)))
    (q : LinearIndependent ℂ b) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ c : ι → ℂ, ‖c‖ = 1 →
      ∃ j ≤ m, 1 / ((m : ℝ) + 1) < ‖∑ i, c i * a n i j‖ := by
  by_contra! bad
  choose n hn c hc low using bad
  have hs : ∀ m, c m ∈ Metric.sphere (0 : ι → ℂ) 1 := by
    intro m
    simpa only [Metric.mem_sphere,dist_zero_right] using hc m
  obtain ⟨v,hv,u,hu,t⟩ := (isCompact_sphere (0 : ι → ℂ) 1).tendsto_subseq hs
  have nv : ‖v‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hv
  have tn : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have zu := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hu.tendsto_atTop
  have vanish : ∑ i, v i • b i = 0 := by
    funext j
    have w : Tendsto (fun m => ∑ i, c (u m) i * a (n (u m)) i j) atTop
        (𝓝 (∑ i, v i * b i j)) :=
      tendsto_finsetSum _ fun i _ =>
        (tendsto_pi_nhds.mp t i).mul ((p i j).comp (tn.comp hu.tendsto_atTop))
    have z := le_of_tendsto_of_tendsto w.norm zu
      ((hu.tendsto_atTop.eventually (eventually_ge_atTop j)).mono fun m k => low (u m) j k)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using norm_le_zero_iff.mp z
  have e : v = 0 := funext (Fintype.linearIndependent_iff.mp q v vanish)
  simp [e] at nv

#print axioms finite_detection

end YMCS.Resolved
